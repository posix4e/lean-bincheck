import LeanBinCheck.Manifest
import LeanBinCheck.Doit

/-!
# Multi-ISA Binary Disassembly Parser, Static Taint/Residue Analyzer, and Soundness Proof

Implements:
1. Multi-ISA lifted instruction IR (`Operand`, `Instr`, `FnIR`).
2. `objdump -d` / `llvm-objdump -d` parser supporting BOTH macOS ARM64 Mach-O
   and Linux x86-64 ELF disassembly (AT&T syntax).
3. All-path fixed-point abstract taint and stack/heap residue analyzer
   (`auditFn : Isa → SymbolSpec → FnIR → AuditReport`), checking:
   - secret-dependent conditional branches (`secretBranches`)
   - secret-dependent memory addresses (`secretAddrs`)
   - non-DOIT / non-DIT instructions on secret operands (`nonDoitOps`)
   - stack spills (`secretSpillStores`, `liveSecretSlotsAtCall`, `unwipedSecretSlotsAtRet`)
   - explicit heap zero-stores before `free` (`zeroStoresBeforeFree` vs `expectWipeBytes`)
   - non-`NDEBUG` assert calls (`assertCalls`) and outlined functions (`outlinedCalls`)
4. Operational semantics and kernel-checked soundness theorems:
   - `step_noninterference`
   - `ret_residue_independent`
   - `audit_clean_noninterference`
-/

namespace LeanBinCheck.Audit

open LeanBinCheck.Manifest
open LeanBinCheck.Doit

/-! ## Section 1: Multi-ISA Instruction IR -/

inductive Operand where
  | reg   (name : String)
  | imm   (val : Int)
  | mem   (base : String) (index : Option String) (disp : Int) (scale : Nat := 1)
  | label (target : String) (addr : Option Nat := none)
  deriving Repr, BEq, DecidableEq, Inhabited

structure Instr where
  addr     : Nat
  mnemonic : String
  operands : List Operand
  raw      : String := ""
  deriving Repr, BEq, DecidableEq, Inhabited

structure FnIR where
  name   : String
  isa    : Isa
  instrs : List Instr
  deriving Repr, BEq, Inhabited

/-! ## Section 2: `objdump -d` / `llvm-objdump -d` Disassembly Parser -/

private def trimStr (s : String) : String :=
  s.trimAscii.toString

private def hexCharVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def parseHexNat? (s : String) : Option Nat :=
  let t := trimStr s
  let t := if strStartsWith t "0x" || strStartsWith t "0X" then (t.drop 2).toString else t
  let cs := t.toList
  if cs.isEmpty then none
  else
    cs.foldlM (fun acc c =>
      match hexCharVal c with
      | some d => some (acc * 16 + d)
      | none   => none) 0

def parseDecNat? (s : String) : Option Nat :=
  let cs := (trimStr s).toList
  if cs.isEmpty then none
  else
    cs.foldlM (fun acc c =>
      if c.isDigit then some (acc * 10 + (c.toNat - '0'.toNat)) else none) 0

def parseIntLit? (s : String) : Option Int :=
  let t := trimStr s
  let (neg, body) :=
    if strStartsWith t "-" then (true, (t.drop 1).toString)
    else if strStartsWith t "+" then (false, (t.drop 1).toString)
    else (false, t)
  let nOpt :=
    if strStartsWith body "0x" || strStartsWith body "0X" then parseHexNat? body
    else parseDecNat? body
  match nOpt with
  | some n => some (if neg then -(Int.ofNat n) else Int.ofNat n)
  | none   => none

/-- Detect target ISA from `objdump -d` header text. -/
def detectIsaFromObjdump (txt : String) : Option Isa :=
  let low := txt.toLower
  if (low.splitOn "arm64").length > 1 || (low.splitOn "aarch64").length > 1 then
    some .arm64
  else if (low.splitOn "x86-64").length > 1 || (low.splitOn "x86_64").length > 1 then
    some .x86_64
  else
    none

private def stripLineComment (isa : Isa) (s : String) : String :=
  let s1 := match s.splitOn "//" with | h :: _ => h | [] => s
  let s2 := match s1.splitOn ";" with | h :: _ => h | [] => s1
  let s3 := match isa with
    | .x86_64 => match s2.splitOn "#" with | h :: _ => h | [] => s2
    | .arm64  => s2
  trimStr s3

private def splitOperandsTop (s : String) : List String :=
  let rec go : List Char → Nat → List Char → List String → List String
    | [], _, cur, acc =>
      let tok := trimStr (String.ofList cur.reverse)
      let acc' := if tok.isEmpty then acc else tok :: acc
      acc'.reverse
    | c :: rest, depth, cur, acc =>
      if c == '(' || c == '[' then
        go rest (depth + 1) (c :: cur) acc
      else if c == ')' || c == ']' then
        go rest (depth - 1) (c :: cur) acc
      else if c == ',' && depth == 0 then
        let tok := trimStr (String.ofList cur.reverse)
        let acc' := if tok.isEmpty then acc else tok :: acc
        go rest 0 [] acc'
      else
        go rest depth (c :: cur) acc
  go s.toList 0 [] []

private def extractAngleLabel? (s : String) : Option String :=
  let cs := s.toList
  let rec findLt : List Char → Option (List Char)
    | [] => none
    | '<' :: rest => some rest
    | _ :: rest => findLt rest
  let rec takeUntilGt : List Char → List Char → Option String
    | [], _ => none
    | '>' :: _, acc => some (String.ofList acc.reverse)
    | c :: rest, acc => takeUntilGt rest (c :: acc)
  match findLt cs with
  | some rest => takeUntilGt rest []
  | none      => none

private def stripPercent (s : String) : String :=
  let t := trimStr s
  if strStartsWith t "%" then (t.drop 1).toString else t

private def parseX86Mem (s : String) : Option Operand :=
  let s' := match s.splitOn ":" with
    | [_, rhs] => trimStr rhs
    | _        => trimStr s
  match s'.splitOn "(" with
  | [dispStr, rest] =>
    let inside := match rest.splitOn ")" with | h :: _ => trimStr h | [] => ""
    if inside.isEmpty then none
    else
      let disp :=
        if (trimStr dispStr).isEmpty then 0
        else (parseIntLit? dispStr).getD 0
      let parts := (inside.splitOn ",").map trimStr
      match parts with
      | [b] =>
        let bn := Isa.normalizeReg .x86_64 (stripPercent b)
        some (.mem bn none disp 1)
      | [b, idx] =>
        let bn := if b.isEmpty then "rip" else Isa.normalizeReg .x86_64 (stripPercent b)
        let idxOpt := if idx.isEmpty then none else some (Isa.normalizeReg .x86_64 (stripPercent idx))
        some (.mem bn idxOpt disp 1)
      | b :: idx :: sc :: _ =>
        let bn := if b.isEmpty then "rip" else Isa.normalizeReg .x86_64 (stripPercent b)
        let idxOpt := if idx.isEmpty then none else some (Isa.normalizeReg .x86_64 (stripPercent idx))
        let scale := (parseDecNat? sc).getD 1
        some (.mem bn idxOpt disp scale)
      | [] => none
  | _ => none

private def parseX86Operand (tok : String) : Operand :=
  let t := trimStr tok
  if strStartsWith t "$" then
    let lit := (t.drop 1).toString
    .imm ((parseIntLit? lit).getD 0)
  else if containsChar t '(' then
    match parseX86Mem t with
    | some op => op
    | none    => .label t none
  else if strStartsWith t "%" then
    .reg (Isa.normalizeReg .x86_64 (stripPercent t))
  else if strStartsWith t "*" then
    let inner := (t.drop 1).toString
    if strStartsWith inner "%" then .reg (Isa.normalizeReg .x86_64 (stripPercent inner))
    else if containsChar inner '(' then (parseX86Mem inner).getD (.label inner none)
    else .label inner none
  else
    match extractAngleLabel? t with
    | some lbl =>
      let addrStr := match t.splitOn " " with | h :: _ => h | [] => ""
      .label lbl (parseHexNat? addrStr)
    | none =>
      match parseHexNat? t with
      | some a => .label t (some a)
      | none   => .label t none

private def isArm64RegTok (s : String) : Bool :=
  let t := normMnem s
  t == "sp" || t == "wsp" || t == "xzr" || t == "wzr" || t == "fp" || t == "lr" ||
  match t.toList with
  | 'x' :: d :: _ | 'w' :: d :: _ | 'v' :: d :: _ | 'q' :: d :: _ | 'd' :: d :: _ | 's' :: d :: _ | 'h' :: d :: _ | 'b' :: d :: _ =>
    d.isDigit
  | _ => false

private def parseArm64Mem (tok : String) : Option Operand :=
  let t := trimStr tok
  let t := if t.endsWith "!" then (t.dropEnd 1).toString else t
  if !strStartsWith t "[" then none
  else
    let inner := match (t.drop 1).toString.splitOn "]" with
      | h :: _ => trimStr h
      | []     => ""
    let parts := (inner.splitOn ",").map trimStr
    match parts with
    | [b] =>
      some (.mem (Isa.normalizeReg .arm64 b) none 0 1)
    | [b, second] =>
      let bn := Isa.normalizeReg .arm64 b
      if strStartsWith second "#" then
        let disp := (parseIntLit? (second.drop 1).toString).getD 0
        some (.mem bn none disp 1)
      else if isArm64RegTok second then
        some (.mem bn (some (Isa.normalizeReg .arm64 second)) 0 1)
      else
        some (.mem bn none 0 1)
    | b :: second :: shiftPart :: _ =>
      let bn := Isa.normalizeReg .arm64 b
      let idxOpt := if isArm64RegTok second then some (Isa.normalizeReg .arm64 second) else none
      let scale :=
        if strStartsWith (normMnem shiftPart) "lsl" then
          match shiftPart.splitOn "#" with
          | [_, sh] =>
            let shAmt := (parseDecNat? sh).getD 0
            Nat.pow 2 shAmt
          | _ => 1
        else 1
      some (.mem bn idxOpt 0 scale)
    | [] => none

private def parseArm64Operand (tok : String) : Operand :=
  let t := trimStr tok
  if strStartsWith t "#" then
    .imm ((parseIntLit? (t.drop 1).toString).getD 0)
  else if strStartsWith t "[" then
    (parseArm64Mem t).getD (.label t none)
  else if isArm64RegTok t then
    .reg (Isa.normalizeReg .arm64 t)
  else
    match extractAngleLabel? t with
    | some lbl =>
      let addrStr := match t.splitOn " " with | h :: _ => h | [] => ""
      .label lbl (parseHexNat? addrStr)
    | none =>
      match parseIntLit? t with
      | some n => .imm n
      | none   => .label t none

private def isHexByteToken (s : String) : Bool :=
  let cs := s.toList
  (cs.length == 2 || cs.length == 8) && cs.all (fun c => (hexCharVal c).isSome)

private def splitMnemonicAndOps (isa : Isa) (body : String) : Option (String × String) :=
  let b := stripLineComment isa body
  if b.isEmpty then none
  else
    let rec takeTok : List Char → List Char → (String × String)
      | [], acc => (String.ofList acc.reverse, "")
      | c :: rest, acc =>
        if c == ' ' || c == '\t' then
          (String.ofList acc.reverse, trimStr (String.ofList rest))
        else
          takeTok rest (c :: acc)
    let (tok1, rest1) := takeTok b.toList []
    if tok1.isEmpty then none
    else if isa == .x86_64 && (normMnem tok1 == "lock" || normMnem tok1 == "rep" || normMnem tok1 == "repz" || normMnem tok1 == "repnz") then
      let (tok2, rest2) := takeTok rest1.toList []
      if tok2.isEmpty then some (normMnem tok1, "")
      else some (normMnem tok1 ++ " " ++ normMnem tok2, rest2)
    else
      some (normMnem tok1, rest1)

/-- Parse a single disassembly instruction line of `objdump -d` / `llvm-objdump -d`. -/
def parseInstrLine (isa : Isa) (line : String) : Option Instr :=
  let trimmed := trimStr line
  match trimmed.splitOn ":" with
  | addrPart :: restParts =>
    if restParts.isEmpty then none
    else
      match parseHexNat? addrPart with
      | none => none
      | some addr =>
        let afterColon := String.intercalate ":" restParts
        let tabParts := afterColon.splitOn "\t"
        let asmText :=
          match tabParts with
          | [] => ""
          | [single] =>
            let words := (single.splitOn " ").filter (fun w => !w.isEmpty)
            let rec dropHex : List String → List String
              | w :: ws => if isHexByteToken w then dropHex ws else w :: ws
              | []      => []
            String.intercalate " " (dropHex words)
          | _ :: restTabs =>
            let nonEmpty := restTabs.filter (fun s => !(trimStr s).isEmpty)
            match nonEmpty with
            | [] => ""
            | first :: more =>
              let firstWords := (first.splitOn " ").filter (fun w => !w.isEmpty)
              if !more.isEmpty && !firstWords.isEmpty && firstWords.all isHexByteToken then
                String.intercalate " " more
              else
                String.intercalate " " (first :: more)
        match splitMnemonicAndOps isa asmText with
        | none => none
        | some (mnem, opsText) =>
          let rawOps := if opsText.isEmpty then [] else splitOperandsTop opsText
          let ops := match isa with
            | .x86_64 => rawOps.map parseX86Operand
            | .arm64  => rawOps.map parseArm64Operand
          some { addr, mnemonic := mnem, operands := ops, raw := trimmed }
  | [] => none

private def parseFnHeader? (line : String) : Option String :=
  let t := trimStr line
  if t.endsWith ">:" then
    extractAngleLabel? t
  else none

/-- Parse complete `objdump -d` output into a list of `FnIR` functions. -/
def parseObjdump (isa : Isa) (text : String) : List FnIR :=
  let lines := text.splitOn "\n"
  let rec go : List String → Option String → List Instr → List FnIR → List FnIR
    | [], curName, curIns, acc =>
      let acc' : List FnIR := match curName with
        | some nm => ({ name := nm, isa, instrs := curIns.reverse } : FnIR) :: acc
        | none    => acc
      acc'.reverse
    | ln :: rest, curName, curIns, acc =>
      match parseFnHeader? ln with
      | some newName =>
        let acc' : List FnIR := match curName with
          | some nm => ({ name := nm, isa, instrs := curIns.reverse } : FnIR) :: acc
          | none    => acc
        go rest (some newName) [] acc'
      | none =>
        match curName with
        | none => go rest none [] acc
        | some nm =>
          match parseInstrLine isa ln with
          | some ins => go rest (some nm) (ins :: curIns) acc
          | none     => go rest (some nm) curIns acc
  go lines none [] []

/-- Look up a manifest symbol name inside parsed `FnIR`s (matching Mach-O `_sym` or ELF `sym`). -/
def findSymbolFn (fns : List FnIR) (sym : String) : Option FnIR :=
  let matchesExact (fn : FnIR) : Bool :=
    fn.name == sym || fn.name == "_" ++ sym
  match fns.find? matchesExact with
  | some fn => some fn
  | none    =>
    let symNoUnderscore := if strStartsWith sym "_" then (sym.drop 1).toString else sym
    fns.find? (fun fn => fn.name == symNoUnderscore || fn.name == "_" ++ symNoUnderscore)

/-! ## Section 3: Abstract Domain & Static All-Path Taint / Residue Analyzer -/

/-- Abstract value lattice tracked per architectural register. -/
inductive AbsVal where
  | pub
  | pubZero
  | sec
  | objPtr (objId : Nat) (off : Int)
  | spOff  (off : Int)
  deriving Repr, BEq, DecidableEq, Inhabited

def AbsVal.isSecret : AbsVal → Bool
  | .sec => true
  | _    => false

def AbsVal.isZero : AbsVal → Bool
  | .pubZero => true
  | _        => false

def joinVal : AbsVal → AbsVal → AbsVal
  | .sec, _ => .sec
  | _, .sec => .sec
  | .pubZero, .pubZero => .pubZero
  | .objPtr i1 o1, .objPtr i2 o2 => if i1 == i2 && o1 == o2 then .objPtr i1 o1 else .pub
  | .spOff o1, .spOff o2 => if o1 == o2 then .spOff o1 else .pub
  | _, _ => .pub

/-- Abstract machine state at a program point. -/
structure AbsState where
  regs          : List (String × AbsVal)
  flagsTaint    : Bool
  stackSecret   : List Int
  wipedObjBytes : List (Nat × Int)
  deriving Repr, BEq, Inhabited

def AbsState.getRegRaw (st : AbsState) (isa : Isa) (nr : String) : AbsVal :=
  if isa == .arm64 && nr == "xzr" then .pubZero
  else
    match st.regs.find? (fun p => p.1 == nr) with
    | some (_, v) => v
    | none        => .pub

def AbsState.getReg (st : AbsState) (isa : Isa) (r : String) : AbsVal :=
  st.getRegRaw isa (isa.normalizeReg r)

def AbsState.setRegRaw (st : AbsState) (isa : Isa) (nr : String) (v : AbsVal) : AbsState :=
  if isa == .arm64 && nr == "xzr" then st
  else
    let filtered := st.regs.filter (fun p => p.1 != nr)
    { st with regs := (nr, v) :: filtered }

def AbsState.setReg (st : AbsState) (isa : Isa) (r : String) (v : AbsVal) : AbsState :=
  st.setRegRaw isa (isa.normalizeReg r) v

def AbsState.isStackSecret (st : AbsState) (off : Int) : Bool :=
  st.stackSecret.contains off

def AbsState.markStackSecret (st : AbsState) (off : Int) : AbsState :=
  if st.stackSecret.contains off then st
  else { st with stackSecret := off :: st.stackSecret }

def AbsState.clearStackSecret (st : AbsState) (off : Int) : AbsState :=
  { st with stackSecret := st.stackSecret.filter (· != off) }

def AbsState.addWipedBytes (st : AbsState) (objId : Nat) (baseOff : Int) (width : Nat) : AbsState :=
  let rec addRange : Nat → List (Nat × Int) → List (Nat × Int)
    | 0, acc => acc
    | k + 1, acc =>
      let entry := (objId, baseOff + Int.ofNat k)
      let acc' := if acc.contains entry then acc else entry :: acc
      addRange k acc'
  { st with wipedObjBytes := addRange width st.wipedObjBytes }

private def unionIntList (a b : List Int) : List Int :=
  b.foldl (fun acc x => if acc.contains x then acc else x :: acc) a

private def interPairList (a b : List (Nat × Int)) : List (Nat × Int) :=
  a.filter (fun x => b.contains x)

/-- Join two abstract states at a CFG merge point:
    - Register taint, `flagsTaint`, and `stackSecret` use MAY-join (union).
    - `wipedObjBytes` uses MUST-join (intersection). -/
def joinAbsState (isa : Isa) (a b : AbsState) : AbsState :=
  let keys :=
    let ka := a.regs.map Prod.fst
    let kb := b.regs.map Prod.fst
    kb.foldl (fun acc k => if acc.contains k then acc else k :: acc) ka
  let mergedRegs := keys.map (fun k => (k, joinVal (a.getRegRaw isa k) (b.getRegRaw isa k)))
  {
    regs          := mergedRegs
    flagsTaint    := a.flagsTaint || b.flagsTaint
    stackSecret   := unionIntList a.stackSecret b.stackSecret
    wipedObjBytes := interPairList a.wipedObjBytes b.wipedObjBytes
  }

/-- Build the initial abstract entry state for `spec` on `isa`. -/
def initAbsState (isa : Isa) (spec : SymbolSpec) : AbsState :=
  let st0 : AbsState := {
    regs := [(isa.spReg, .spOff 0)]
    flagsTaint := false
    stackSecret := []
    wipedObjBytes := []
  }
  let st1 := spec.pubRegs.foldl (fun st r => st.setReg isa r .pub) st0
  let rec addObjs : Nat → List ObjShape → AbsState → AbsState
    | _, [], st => st
    | idx, o :: rest, st =>
      addObjs (idx + 1) rest (st.setReg isa o.reg (.objPtr idx 0))
  let st2 := addObjs 0 spec.objShapes st1
  spec.secretRegs.foldl (fun st r => st.setReg isa r .sec) st2

/-! ### Instruction Semantic Helpers -/

def isNopMnem (mnem : String) : Bool :=
  let m := normMnem mnem
  m ∈ ["nop", "nopl", "nopw", "endbr64", "bti", "hint", "lfence", "mfence", "sfence", "dmb", "dsb", "isb"]

def isLeaMnem (mnem : String) : Bool :=
  let m := normMnem mnem
  m ∈ ["lea", "leal", "leaq"]

def isX86MovMnem (m : String) : Bool :=
  m ∈ ["mov", "movb", "movw", "movl", "movq", "movabs", "movabsq",
       "movzx", "movzbl", "movzwl", "movzbq", "movzwq",
       "movsx", "movsbl", "movswl", "movsbq", "movswq", "movsxd", "movslq"]

def isX86XorMnem (m : String) : Bool :=
  m ∈ ["xor", "xorb", "xorw", "xorl", "xorq"]

def isX86SubMnem (m : String) : Bool :=
  m ∈ ["sub", "subb", "subw", "subl", "subq"]

def isX86AddMnem (m : String) : Bool :=
  m ∈ ["add", "addb", "addw", "addl", "addq"]

def isFlagOnlyMnem (isa : Isa) (mnem : String) : Bool :=
  let m := normMnem mnem
  match isa with
  | .x86_64 => m ∈ ["cmp", "cmpb", "cmpw", "cmpl", "cmpq", "test", "testb", "testw", "testl", "testq"]
  | .arm64  => m ∈ ["cmp", "cmn", "tst", "ccmp", "ccmn"]

def isFlagSettingAlu (isa : Isa) (mnem : String) : Bool :=
  let m := normMnem mnem
  match isa with
  | .x86_64 =>
    m ∈ [
      "add", "addb", "addw", "addl", "addq", "adc", "adcb", "adcw", "adcl", "adcq",
      "sub", "subb", "subw", "subl", "subq", "sbb", "sbbb", "sbbw", "sbbl", "sbbq",
      "neg", "negb", "negw", "negl", "negq", "inc", "incb", "incw", "incl", "incq",
      "dec", "decb", "decw", "decl", "decq",
      "and", "andb", "andw", "andl", "andq", "or", "orb", "orw", "orl", "orq",
      "xor", "xorb", "xorw", "xorl", "xorq",
      "shl", "shlb", "shlw", "shll", "shlq", "sal", "salb", "salw", "sall", "salq",
      "shr", "shrb", "shrw", "shrl", "shrq", "sar", "sarb", "sarw", "sarl", "sarq",
      "cmp", "cmpb", "cmpw", "cmpl", "cmpq", "test", "testb", "testw", "testl", "testq"
    ]
  | .arm64 =>
    m ∈ ["adds", "adcs", "subs", "sbcs", "negs", "ngcs", "ands", "bics", "cmp", "cmn", "tst", "ccmp", "ccmn"]

def isCondSelectMnem (isa : Isa) (mnem : String) : Bool :=
  let m := normMnem mnem
  match isa with
  | .x86_64 => strStartsWith m "cmov" || strStartsWith m "set"
  | .arm64  => m ∈ ["csel", "csinc", "csinv", "csneg", "cset", "csetm", "cinc", "cinv", "cneg"]

def storeWidthBytes (isa : Isa) (mnem : String) : Nat :=
  let m := normMnem mnem
  match isa with
  | .x86_64 =>
    if m == "movb" then 1
    else if m == "movw" then 2
    else if m == "movl" then 4
    else 8
  | .arm64 =>
    if m == "strb" || m == "sturb" then 1
    else if m == "strh" || m == "sturh" then 2
    else if m == "stp" then 16
    else 8

private def isAssertTarget (target : String) : Bool :=
  let low := target.toLower
  (low.splitOn "assert").length > 1 ||
  (low.splitOn "abort").length > 1 ||
  (low.splitOn "panic").length > 1 ||
  (low.splitOn "chk_fail").length > 1

private def isOutlinedTarget (target : String) : Bool :=
  let low := target.toLower
  (low.splitOn "outlined_function").length > 1

private def isFreeTarget (target : String) : Bool :=
  let low := target.toLower
  low == "free" || low == "_free" || strStartsWith low "free@" ||
  low == "__wrap_free" || low == "___wrap_free" ||
  low == "bc_test_free" || low == "_bc_test_free"

/-- Evaluate abstract value of a source operand. -/
def evalAbsOperand (isa : Isa) (st : AbsState) : Operand → AbsVal
  | .reg r => st.getReg isa r
  | .imm n => if n == 0 then .pubZero else .pub
  | .label _ _ => .pub
  | .mem base idx disp _ =>
    let bv := st.getReg isa base
    let iv := match idx with | some ir => st.getReg isa ir | none => .pub
    if bv.isSecret || iv.isSecret then .sec
    else
      match bv with
      | .objPtr _ _ => .sec
      | .spOff off  =>
        if st.isStackSecret (off + disp) then .sec else .pub
      | _ => .pub

def hasSimdOperand (isa : Isa) (ins : Instr) : Bool :=
  ins.operands.any fun
    | .reg r => isSimdReg isa r
    | .mem b idx _ _ => isSimdReg isa b || (match idx with | some i => isSimdReg isa i | none => false)
    | _ => false

def memOpHasSecretAddr (isa : Isa) (st : AbsState) : Operand → Bool
  | .mem base idx _ _ =>
    (st.getReg isa base).isSecret ||
    (match idx with | some ir => (st.getReg isa ir).isSecret | none => false)
  | _ => false

def instrHasSecretBranch (isa : Isa) (ins : Instr) (st : AbsState) : Bool :=
  if !isCondBranchOp isa ins.mnemonic then false
  else
    let m := normMnem ins.mnemonic
    if isa == .arm64 && m ∈ ["cbz", "cbnz", "tbz", "tbnz"] then
      match ins.operands with
      | .reg r :: _ => (st.getReg isa r).isSecret
      | _           => false
    else
      st.flagsTaint

def instrHasSecretAddr (isa : Isa) (ins : Instr) (st : AbsState) : Bool :=
  if isNopMnem ins.mnemonic || isLeaMnem ins.mnemonic then false
  else ins.operands.any (memOpHasSecretAddr isa st)

def instrTouchesSecret (isa : Isa) (ins : Instr) (st : AbsState) : Bool :=
  let opSec := ins.operands.any (fun op => (evalAbsOperand isa st op).isSecret)
  let flgSec := isCondSelectMnem isa ins.mnemonic && st.flagsTaint
  let implDivSec :=
    isa == .x86_64 && isDivOp .x86_64 ins.mnemonic &&
    ((st.getRegRaw .x86_64 "rax").isSecret || (st.getRegRaw .x86_64 "rdx").isSecret)
  opSec || flgSec || implDivSec

def instrIsNonDoitViolation (isa : Isa) (ins : Instr) (st : AbsState) : Bool :=
  if isBranchOp isa ins.mnemonic || isCallOp isa ins.mnemonic || isRetOp isa ins.mnemonic then
    false
  else if !instrTouchesSecret isa ins st then
    false
  else
    !(isTimingSafeOp isa ins.mnemonic) || hasSimdOperand isa ins

/-- Combined single-step safety predicate used by BOTH `auditFn` AND `step_noninterference`. -/
def stepCheckSafe (isa : Isa) (ins : Instr) (st : AbsState) : Bool :=
  !(instrHasSecretBranch isa ins st) &&
  !(instrHasSecretAddr isa ins st) &&
  !(instrIsNonDoitViolation isa ins st)

/-! ### Modular Abstract Transfer Functions -/

def stepStoreAbs (isa : Isa) (mnem : String) (srcVal : AbsVal) (memOp : Operand) (st : AbsState) : (AbsState × Nat) :=
  match memOp with
  | .mem base idx disp _ =>
    let bv := st.getReg isa base
    let iv := match idx with | some ir => st.getReg isa ir | none => .pub
    if iv.isSecret then (st, 0)
    else
      match bv with
      | .spOff spBase =>
        let slot := spBase + disp
        if srcVal.isSecret then (st.markStackSecret slot, 1)
        else (st.clearStackSecret slot, 0)
      | .objPtr objId objBase =>
        if isZeroStore isa mnem srcVal.isZero then
          (st.addWipedBytes objId (objBase + disp) (storeWidthBytes isa mnem), 0)
        else (st, 0)
      | _ => (st, 0)
  | _ => (st, 0)

def evalArm64AluAbs (m : String) (srcs : List Operand) (st : AbsState) : AbsVal :=
  match m, srcs with
  | "mov", [s] => evalAbsOperand .arm64 st s
  | "movz", [.imm 0] => .pubZero
  | "add", [.reg s, .imm k] =>
    match st.getReg .arm64 s with
    | .spOff off    => .spOff (off + k)
    | .objPtr i off => .objPtr i (off + k)
    | .sec          => .sec
    | _             => .pub
  | "sub", [.reg s, .imm k] =>
    match st.getReg .arm64 s with
    | .spOff off    => .spOff (off - k)
    | .objPtr i off => .objPtr i (off - k)
    | .sec          => .sec
    | _             => .pub
  | "eor", [.reg s1, .reg s2] =>
    if Isa.normalizeReg .arm64 s1 == Isa.normalizeReg .arm64 s2 then .pubZero
    else if (st.getReg .arm64 s1).isSecret || (st.getReg .arm64 s2).isSecret then .sec
    else .pub
  | _, _ =>
    if srcs.any (fun op => (evalAbsOperand .arm64 st op).isSecret) then .sec else .pub

def evalX86TwoOpAbs (m : String) (src : Operand) (nd : String) (st : AbsState) : AbsVal :=
  if isX86MovMnem m then
    evalAbsOperand .x86_64 st src
  else if isX86XorMnem m then
    match src with
    | .reg s =>
      if Isa.normalizeReg .x86_64 s == nd then .pubZero
      else if (st.getReg .x86_64 s).isSecret || (st.getRegRaw .x86_64 nd).isSecret then .sec
      else .pub
    | _ =>
      if (evalAbsOperand .x86_64 st src).isSecret || (st.getRegRaw .x86_64 nd).isSecret then .sec
      else .pub
  else if isX86SubMnem m then
    match src, st.getRegRaw .x86_64 nd with
    | .imm k, .spOff off    => .spOff (off - k)
    | .imm k, .objPtr i off => .objPtr i (off - k)
    | .imm _, .sec          => .sec
    | .imm _, _             => .pub
    | .reg s, _ =>
      if Isa.normalizeReg .x86_64 s == nd then .pubZero
      else if (st.getReg .x86_64 s).isSecret || (st.getRegRaw .x86_64 nd).isSecret then .sec
      else .pub
    | _, _ =>
      if (evalAbsOperand .x86_64 st src).isSecret || (st.getRegRaw .x86_64 nd).isSecret then .sec
      else .pub
  else if isX86AddMnem m then
    match src, st.getRegRaw .x86_64 nd with
    | .imm k, .spOff off    => .spOff (off + k)
    | .imm k, .objPtr i off => .objPtr i (off + k)
    | .imm _, .sec          => .sec
    | .imm _, _             => .pub
    | _, _ =>
      if (evalAbsOperand .x86_64 st src).isSecret || (st.getRegRaw .x86_64 nd).isSecret then .sec
      else .pub
  else
    if (evalAbsOperand .x86_64 st src).isSecret || (st.getRegRaw .x86_64 nd).isSecret then .sec
    else .pub

def stepArm64Abs (m : String) (ops : List Operand) (st : AbsState) : (AbsState × Nat) :=
  if m == "stp" then
    match ops with
    | [src1, src2, .mem base idx disp _] =>
      let v1 := evalAbsOperand .arm64 st src1
      let v2 := evalAbsOperand .arm64 st src2
      let (st1, sp1) := stepStoreAbs .arm64 "str" v1 (.mem base idx disp 1) st
      let (st2, sp2) := stepStoreAbs .arm64 "str" v2 (.mem base idx (disp + 8) 1) st1
      (st2, sp1 + sp2)
    | _ => (st, 0)
  else if isStoreMnem .arm64 m then
    match ops with
    | [src, memOp] => stepStoreAbs .arm64 m (evalAbsOperand .arm64 st src) memOp st
    | _ => (st, 0)
  else if m == "ldp" || m == "ldpsw" then
    match ops with
    | [.reg d1, .reg d2, .mem base idx disp _] =>
      let v1 := evalAbsOperand .arm64 st (.mem base idx disp 1)
      let v2 := evalAbsOperand .arm64 st (.mem base idx (disp + 8) 1)
      ((st.setReg .arm64 d1 v1).setReg .arm64 d2 v2, 0)
    | _ => (st, 0)
  else if isFlagOnlyMnem .arm64 m then
    let anySec := ops.any (fun op => (evalAbsOperand .arm64 st op).isSecret)
    ({ st with flagsTaint := anySec }, 0)
  else if isCondSelectMnem .arm64 m then
    match ops with
    | .reg d :: srcs =>
      let anySec := st.flagsTaint || srcs.any (fun op => (evalAbsOperand .arm64 st op).isSecret)
      (st.setReg .arm64 d (if anySec then .sec else .pub), 0)
    | _ => (st, 0)
  else
    match ops with
    | .reg d :: srcs =>
      let resVal := evalArm64AluAbs m srcs st
      let st' := st.setReg .arm64 d resVal
      let st'' := if isFlagSettingAlu .arm64 m then { st' with flagsTaint := resVal.isSecret } else st'
      (st'', 0)
    | _ => (st, 0)

def stepX86Abs (m : String) (ops : List Operand) (st : AbsState) : (AbsState × Nat) :=
  if m == "push" || m == "pushq" then
    let rspVal := st.getRegRaw .x86_64 "rsp"
    let nextRspVal := match rspVal with | .spOff off => .spOff (off - 8) | .sec => .sec | _ => .pub
    let newSp := match rspVal with | .spOff off => off - 8 | _ => -8
    let st1 := st.setRegRaw .x86_64 "rsp" nextRspVal
    match ops with
    | [src] =>
      if (evalAbsOperand .x86_64 st src).isSecret then (st1.markStackSecret newSp, 1)
      else (st1.clearStackSecret newSp, 0)
    | _ => (st1, 0)
  else if m == "pop" || m == "popq" then
    let rspVal := st.getRegRaw .x86_64 "rsp"
    let nextRspVal := match rspVal with | .spOff off => .spOff (off + 8) | .sec => .sec | _ => .pub
    let curSp := match rspVal with | .spOff off => off | _ => 0
    let st1 := st.setRegRaw .x86_64 "rsp" nextRspVal
    match ops with
    | [.reg d] => (st1.setReg .x86_64 d (if st.isStackSecret curSp then .sec else .pub), 0)
    | _ => (st1, 0)
  else if isFlagOnlyMnem .x86_64 m then
    let anySec := ops.any (fun op => (evalAbsOperand .x86_64 st op).isSecret)
    ({ st with flagsTaint := anySec }, 0)
  else if strStartsWith m "set" then
    match ops with
    | [.reg d] => (st.setReg .x86_64 d (if st.flagsTaint then .sec else .pub), 0)
    | _ => (st, 0)
  else if strStartsWith m "cmov" then
    match ops with
    | [src, .reg d] =>
      let anySec := st.flagsTaint || (evalAbsOperand .x86_64 st src).isSecret || (st.getReg .x86_64 d).isSecret
      (st.setReg .x86_64 d (if anySec then .sec else .pub), 0)
    | _ => (st, 0)
  else if isLeaMnem m then
    match ops with
    | [.mem base idx disp _, .reg d] =>
      let bv := st.getReg .x86_64 base
      let iv := match idx with | some ir => st.getReg .x86_64 ir | none => .pub
      let res :=
        if bv.isSecret || iv.isSecret then .sec
        else match bv, idx with
          | .spOff off, none    => .spOff (off + disp)
          | .objPtr i off, none => .objPtr i (off + disp)
          | _, _                => .pub
      (st.setReg .x86_64 d res, 0)
    | _ => (st, 0)
  else if isDivOp .x86_64 m then
    let anySec := (st.getRegRaw .x86_64 "rax").isSecret || (st.getRegRaw .x86_64 "rdx").isSecret ||
                  ops.any (fun op => (evalAbsOperand .x86_64 st op).isSecret)
    let v := if anySec then .sec else .pub
    (((st.setRegRaw .x86_64 "rax" v).setRegRaw .x86_64 "rdx" v), 0)
  else
    match ops with
    | [src, .mem b idx disp sc] =>
      let sv :=
        if isStoreMnem .x86_64 m then evalAbsOperand .x86_64 st src
        else joinVal (evalAbsOperand .x86_64 st src) (evalAbsOperand .x86_64 st (.mem b idx disp sc))
      stepStoreAbs .x86_64 m sv (.mem b idx disp sc) st
    | [src, .reg d] =>
      let nd := Isa.normalizeReg .x86_64 d
      let resVal := evalX86TwoOpAbs m src nd st
      let st' := st.setRegRaw .x86_64 nd resVal
      let st'' := if isFlagSettingAlu .x86_64 m then { st' with flagsTaint := resVal.isSecret } else st'
      (st'', 0)
    | [.reg d] =>
      let nd := Isa.normalizeReg .x86_64 d
      let resVal := if (st.getRegRaw .x86_64 nd).isSecret then .sec else .pub
      let st' := st.setRegRaw .x86_64 nd resVal
      let st'' := if isFlagSettingAlu .x86_64 m then { st' with flagsTaint := resVal.isSecret } else st'
      (st'', 0)
    | [_, src, .reg d] =>
      let anySec := (evalAbsOperand .x86_64 st src).isSecret
      (st.setReg .x86_64 d (if anySec then .sec else .pub), 0)
    | _ => (st, 0)

def stepAbsWithMetrics (isa : Isa) (ins : Instr) (st : AbsState) : (AbsState × Nat) :=
  let m := normMnem ins.mnemonic
  if isNopMnem m || isBranchOp isa m || isRetOp isa m then
    (st, 0)
  else if isCallOp isa m then
    let retReg := match isa with | .x86_64 => "rax" | .arm64 => "x0"
    ({ st.setRegRaw isa retReg .pub with flagsTaint := false }, 0)
  else
    match isa with
    | .arm64  => stepArm64Abs m ins.operands st
    | .x86_64 => stepX86Abs m ins.operands st

def stepAbs (isa : Isa) (ins : Instr) (st : AbsState) : AbsState :=
  (stepAbsWithMetrics isa ins st).1

/-! ### CFG Successor Computation & All-Path Fixed-Point Iteration -/

def instrTargetAddr? (ins : Instr) : Option Nat :=
  ins.operands.findSome? fun
    | .label _ (some a) => some a
    | _                 => none

def instrTargetName? (ins : Instr) : Option String :=
  ins.operands.findSome? fun
    | .label nm _ => some nm
    | _           => none

private def findAddrIndex (addrs : Array Nat) (target : Nat) : Option Nat :=
  let rec go : Nat → Option Nat
    | 0 => none
    | k + 1 =>
      let idx := addrs.size - (k + 1)
      if h : idx < addrs.size then
        if addrs[idx] == target then some idx else go k
      else none
  go addrs.size

private def succIndices (isa : Isa) (addrs : Array Nat) (idx : Nat) (ins : Instr) : List Nat :=
  let nextIdx := if idx + 1 < addrs.size then [idx + 1] else []
  if isRetOp isa ins.mnemonic then
    []
  else if isUncondBranchOp isa ins.mnemonic then
    match instrTargetAddr? ins with
    | some a =>
      match findAddrIndex addrs a with
      | some ti => [ti]
      | none    => []
    | none => []
  else if isCondBranchOp isa ins.mnemonic then
    match instrTargetAddr? ins with
    | some a =>
      match findAddrIndex addrs a with
      | some ti => if ti == idx + 1 then nextIdx else nextIdx ++ [ti]
      | none    => nextIdx
    | none => nextIdx
  else
    nextIdx

/-- Run all-path fixed-point abstract interpretation over `fn.instrs`, returning the
    reachable entry `AbsState` for every instruction index. -/
def computeFixedPoint (isa : Isa) (spec : SymbolSpec) (fn : FnIR) : Array (Option AbsState) :=
  let instrs := fn.instrs.toArray
  let n := instrs.size
  if n == 0 then #[]
  else
    let addrs := instrs.map Instr.addr
    let initStates : Array (Option AbsState) :=
      (Array.replicate n none).set! 0 (some (initAbsState isa spec))
    let maxRounds := n * 8 + 16
    let rec propagateSuccs (outSt : AbsState) (succs : List Nat)
        (states : Array (Option AbsState)) (changed : Bool) : (Array (Option AbsState) × Bool) :=
      match succs with
      | [] => (states, changed)
      | si :: rest =>
        if h : si < states.size then
          match states[si] with
          | none =>
            propagateSuccs outSt rest (states.set si (some outSt)) true
          | some oldSt =>
            let merged := joinAbsState isa oldSt outSt
            if merged == oldSt then
              propagateSuccs outSt rest states changed
            else
              propagateSuccs outSt rest (states.set si (some merged)) true
        else
          propagateSuccs outSt rest states changed
    let rec sweep : Nat → Array (Option AbsState) → Bool → (Array (Option AbsState) × Bool)
      | 0, states, changed => (states, changed)
      | rem + 1, states, changed =>
        let idx := n - (rem + 1)
        let (states', changed') :=
          if h : idx < n then
            match states[idx]? with
            | some (some st) =>
              let ins := instrs[idx]
              let outSt := stepAbs isa ins st
              let succs := succIndices isa addrs idx ins
              propagateSuccs outSt succs states changed
            | _ => (states, changed)
          else (states, changed)
        sweep rem states' changed'
    let rec iterate : Nat → Array (Option AbsState) → Array (Option AbsState)
      | 0, states => states
      | fuel + 1, states =>
        let (states', changed) := sweep n states false
        if changed then iterate fuel states' else states'
    iterate maxRounds initStates

/-! ### Audit Report Structure & `auditFn` -/

structure Violation where
  kind     : String
  addr     : Nat
  mnemonic : String
  detail   : String
  deriving Repr, BEq, Inhabited

structure AuditReport where
  symbol                  : String
  isa                     : Isa
  tier                    : Tier
  instrCount              : Nat
  secretBranches          : Nat
  secretAddrs             : Nat
  nonDoitOps              : List String
  secretSpillStores       : Nat
  liveSecretSlotsAtCall   : Nat
  unwipedSecretSlotsAtRet : Nat
  zeroStoresBeforeFree    : Nat
  expectWipeBytes         : Nat
  assertCalls             : List String
  outlinedCalls           : List String
  violations              : List Violation
  deriving Repr, BEq, Inhabited

def AuditReport.isClean (r : AuditReport) : Bool :=
  r.violations.isEmpty

def AuditReport.findingKinds (r : AuditReport) : List String :=
  r.violations.foldl (fun acc v => if acc.contains v.kind then acc else acc ++ [v.kind]) []

private def maxNat (a b : Nat) : Nat := if a >= b then a else b
private def minNat (a b : Nat) : Nat := if a <= b then a else b

/-- Audit a single disassembled/lifted function `fn` against its `.secret.json` `SymbolSpec`. -/
def auditFn (isa : Isa) (spec : SymbolSpec) (fn : FnIR) : AuditReport :=
  let instrs := fn.instrs.toArray
  let n := instrs.size
  let addrs := instrs.map Instr.addr
  let states := computeFixedPoint isa spec fn
  let rec scan : Nat →
      Nat → Nat → List String → Nat → Nat → Nat → Option Nat → List String → List String → List Violation →
      (Nat × Nat × List String × Nat × Nat × Nat × Option Nat × List String × List String × List Violation)
    | 0, secBr, secAddr, nonDoit, spillStores, liveCall, unwipedRet, minWipeAtFree, asserts, outlined, viols =>
      (secBr, secAddr, nonDoit, spillStores, liveCall, unwipedRet, minWipeAtFree, asserts, outlined, viols)
    | rem + 1, secBr, secAddr, nonDoit, spillStores, liveCall, unwipedRet, minWipeAtFree, asserts, outlined, viols =>
      let idx := n - (rem + 1)
      if h : idx < n then
        let ins := instrs[idx]
        match states[idx]? with
        | some (some st) =>
          let (stAfter, spillDelta) := stepAbsWithMetrics isa ins st
          let spillStores' := spillStores + spillDelta
          let (secBr', viols1) :=
            if instrHasSecretBranch isa ins st then
              (secBr + 1, viols ++ [{
                kind := "secret-branch", addr := ins.addr, mnemonic := ins.mnemonic,
                detail := s!"secret-dependent branch `{ins.mnemonic}`"
              }])
            else (secBr, viols)
          let (secAddr', viols2) :=
            if instrHasSecretAddr isa ins st then
              (secAddr + 1, viols1 ++ [{
                kind := "secret-addr", addr := ins.addr, mnemonic := ins.mnemonic,
                detail := s!"secret-dependent memory address in `{ins.mnemonic}`"
              }])
            else (secAddr, viols1)
          let (nonDoit', viols3) :=
            if instrIsNonDoitViolation isa ins st then
              let tag := match isa with | .x86_64 => "non-DOIT" | .arm64 => "non-DIT"
              (nonDoit ++ [ins.mnemonic], viols2 ++ [{
                kind := "non-doit", addr := ins.addr, mnemonic := ins.mnemonic,
                detail := s!"{tag} opcode `{ins.mnemonic}` on secret operand"
              }])
            else (nonDoit, viols2)
          let isExtTail :=
            isUncondBranchOp isa ins.mnemonic &&
            match instrTargetAddr? ins with
            | some a => (findAddrIndex addrs a).isNone
            | none   => true
          let isCallOrTail := isCallOp isa ins.mnemonic || isExtTail
          let targetName := (instrTargetName? ins).getD ""
          let liveCall' :=
            if isCallOp isa ins.mnemonic then maxNat liveCall st.stackSecret.length
            else liveCall
          let (asserts', viols4) :=
            if isCallOrTail && isAssertTarget targetName then
              (asserts ++ [targetName], viols3 ++ [{
                kind := "assert-call", addr := ins.addr, mnemonic := ins.mnemonic,
                detail := s!"non-NDEBUG assert/panic target `{targetName}`"
              }])
            else if ins.mnemonic ∈ ["ud2", "brk"] then
              (asserts ++ [ins.mnemonic], viols3 ++ [{
                kind := "assert-call", addr := ins.addr, mnemonic := ins.mnemonic,
                detail := s!"trap/assert instruction `{ins.mnemonic}`"
              }])
            else (asserts, viols3)
          let (outlined', viols5) :=
            if isCallOrTail && isOutlinedTarget targetName then
              (outlined ++ [targetName], viols4 ++ [{
                kind := "outlined-call", addr := ins.addr, mnemonic := ins.mnemonic,
                detail := s!"compiler-outlined helper `{targetName}`"
              }])
            else (outlined, viols4)
          let (unwipedRet', viols6) :=
            if (isRetOp isa ins.mnemonic || isExtTail) && !st.stackSecret.isEmpty then
              let cnt := st.stackSecret.length
              (maxNat unwipedRet cnt, viols5 ++ [{
                kind := "unwiped-stack-spill", addr := ins.addr, mnemonic := ins.mnemonic,
                detail := s!"{cnt} unwiped secret stack slot(s) live at `{ins.mnemonic}`"
              }])
            else (unwipedRet, viols5)
          let isWipeCheckPoint :=
            (isCallOp isa ins.mnemonic && isFreeTarget targetName) ||
            isExtTail ||
            isRetOp isa ins.mnemonic
          let minWipe' :=
            if isWipeCheckPoint then
              let wiped := stAfter.wipedObjBytes.length
              match minWipeAtFree with
              | none   => some wiped
              | some m => some (minNat m wiped)
            else minWipeAtFree
          scan rem secBr' secAddr' nonDoit' spillStores' liveCall' unwipedRet' minWipe' asserts' outlined' viols6
        | _ =>
          scan rem secBr secAddr nonDoit spillStores liveCall unwipedRet minWipeAtFree asserts outlined viols
      else
        scan rem secBr secAddr nonDoit spillStores liveCall unwipedRet minWipeAtFree asserts outlined viols
  let (secBr, secAddr, nonDoit, spillStores, liveCall, unwipedRet, minWipeOpt, asserts, outlined, viols0) :=
    scan n 0 0 [] 0 0 0 none [] [] []
  let wipedBytes := minWipeOpt.getD 0
  let viols :=
    if spec.expectWipeBytes > 0 && wipedBytes < spec.expectWipeBytes then
      viols0 ++ [{
        kind := "missing-wipe",
        addr := (fn.instrs.head?.map Instr.addr).getD 0,
        mnemonic := "free",
        detail := s!"explicit heap zero-stores before free: {wipedBytes} B < expected {spec.expectWipeBytes} B (possible -O3 DSE)"
      }]
    else viols0
  {
    symbol                  := spec.symbol
    isa                     := isa
    tier                    := spec.tier
    instrCount              := fn.instrs.length
    secretBranches          := secBr
    secretAddrs             := secAddr
    nonDoitOps              := nonDoit
    secretSpillStores       := spillStores
    liveSecretSlotsAtCall   := liveCall
    unwipedSecretSlotsAtRet := unwipedRet
    zeroStoresBeforeFree    := wipedBytes
    expectWipeBytes         := spec.expectWipeBytes
    assertCalls             := asserts
    outlinedCalls           := outlined
    violations              := viols
  }

/-! ## Section 4: Concrete Operational Semantics & Proved Soundness (`audit_clean_noninterference`) -/

structure ConcState where
  regs   : String → Int
  flags  : Bool
  stack  : Int → Int
  pubMem : Int → Int
  secMem : Int → Int

/-- Microarchitectural observable event emitted by executing a single instruction. -/
inductive ObsEvent where
  | silent
  | branch    (taken : Bool) (target : Option Nat)
  | memAddr   (addrs : List Int)
  | nonDoitOp (mnemonic : String) (operandVals : List Int)
  deriving Repr, BEq, DecidableEq

/-- Two concrete states are low-equivalent w.r.t. abstract state `abs` iff they agree on
    all non-secret registers, non-secret flags, non-secret stack slots, and public memory. -/
def LowEquiv (isa : Isa) (abs : AbsState) (s1 s2 : ConcState) : Prop :=
  (∀ nr : String, (abs.getRegRaw isa nr).isSecret = false → s1.regs nr = s2.regs nr) ∧
  (abs.flagsTaint = false → s1.flags = s2.flags) ∧
  (∀ off : Int, abs.isStackSecret off = false → s1.stack off = s2.stack off) ∧
  (∀ a : Int, s1.pubMem a = s2.pubMem a)

def evalConcMemAddr (isa : Isa) (s : ConcState) (base : String) (idx : Option String) (disp : Int) (scale : Nat) : Int :=
  let b := s.regs (isa.normalizeReg base)
  let i := match idx with | some ir => s.regs (isa.normalizeReg ir) | none => 0
  b + Int.ofNat scale * i + disp

def evalConcOperand (isa : Isa) (abs : AbsState) (s : ConcState) : Operand → Int
  | .reg r => s.regs (isa.normalizeReg r)
  | .imm n => n
  | .label _ a => Int.ofNat (a.getD 0)
  | .mem base idx disp scale =>
    let addr := evalConcMemAddr isa s base idx disp scale
    match abs.getReg isa base with
    | .objPtr _ _ => s.secMem addr
    | .spOff off  => s.stack (off + disp)
    | _           => s.pubMem addr

def evalConcBranchCond (isa : Isa) (ins : Instr) (s : ConcState) : Bool :=
  let m := normMnem ins.mnemonic
  if isa == .arm64 && m ∈ ["cbz", "cbnz", "tbz", "tbnz"] then
    match ins.operands with
    | .reg r :: _ => s.regs (isa.normalizeReg r) == 0
    | _           => false
  else
    s.flags

def obsOfInstr (isa : Isa) (abs : AbsState) (ins : Instr) (s : ConcState) : ObsEvent :=
  if isCondBranchOp isa ins.mnemonic then
    .branch (evalConcBranchCond isa ins s) (instrTargetAddr? ins)
  else if !isNopMnem ins.mnemonic && !isLeaMnem ins.mnemonic &&
          ins.operands.any (fun op => match op with | .mem _ _ _ _ => true | _ => false) then
    let addrs := ins.operands.filterMap fun
      | .mem b idx disp sc => some (evalConcMemAddr isa s b idx disp sc)
      | _                  => none
    .memAddr addrs
  else if !isBranchOp isa ins.mnemonic && !isCallOp isa ins.mnemonic &&
          !isRetOp isa ins.mnemonic &&
          (!(isTimingSafeOp isa ins.mnemonic) || hasSimdOperand isa ins) then
    .nonDoitOp ins.mnemonic (ins.operands.map (evalConcOperand isa abs s))
  else
    .silent

def combineVals (mnem : String) (vs : List Int) : Int :=
  vs.foldl (fun acc v => acc + v) (Int.ofNat mnem.length)

def writeConcRegRaw (isa : Isa) (st : ConcState) (nr : String) (v : Int) : ConcState :=
  if isa == .arm64 && nr == "xzr" then st
  else { st with regs := fun k => if k == nr then v else st.regs k }

def writeConcReg (isa : Isa) (st : ConcState) (r : String) (v : Int) : ConcState :=
  writeConcRegRaw isa st (isa.normalizeReg r) v

def writeConcStack (st : ConcState) (slot : Int) (v : Int) : ConcState :=
  { st with stack := fun k => if k == slot then v else st.stack k }

def stepStoreConc (isa : Isa) (abs : AbsState) (st : ConcState) (v : Int) (memOp : Operand) : ConcState :=
  match memOp with
  | .mem base idx disp _ =>
    let iv := match idx with | some ir => abs.getReg isa ir | none => .pub
    if iv.isSecret then st
    else
      match abs.getReg isa base with
      | .spOff spBase => writeConcStack st (spBase + disp) v
      | _             => st
  | _ => st

def evalArm64AluConc (m : String) (srcs : List Operand) (abs : AbsState) (s : ConcState) : Int :=
  match m, srcs with
  | "mov", [src] => evalConcOperand .arm64 abs s src
  | "movz", [.imm 0] => 0
  | "add", [.reg src, .imm k] => s.regs (Isa.normalizeReg .arm64 src) + k
  | "sub", [.reg src, .imm k] => s.regs (Isa.normalizeReg .arm64 src) - k
  | "eor", [.reg r1, .reg r2] =>
    if Isa.normalizeReg .arm64 r1 == Isa.normalizeReg .arm64 r2 then 0
    else combineVals m [s.regs (Isa.normalizeReg .arm64 r1), s.regs (Isa.normalizeReg .arm64 r2)]
  | _, _ => combineVals m (srcs.map (evalConcOperand .arm64 abs s))

def evalX86TwoOpConc (m : String) (src : Operand) (nd : String) (abs : AbsState) (s : ConcState) : Int :=
  if isX86MovMnem m then
    evalConcOperand .x86_64 abs s src
  else if isX86XorMnem m then
    match src with
    | .reg sr =>
      if Isa.normalizeReg .x86_64 sr == nd then 0
      else combineVals m [s.regs (Isa.normalizeReg .x86_64 sr), s.regs nd]
    | _ => combineVals m [evalConcOperand .x86_64 abs s src, s.regs nd]
  else if isX86SubMnem m then
    match src with
    | .imm k => s.regs nd - k
    | .reg sr =>
      if Isa.normalizeReg .x86_64 sr == nd then 0
      else combineVals m [s.regs (Isa.normalizeReg .x86_64 sr), s.regs nd]
    | _ => combineVals m [evalConcOperand .x86_64 abs s src, s.regs nd]
  else if isX86AddMnem m then
    match src with
    | .imm k => s.regs nd + k
    | _      => combineVals m [evalConcOperand .x86_64 abs s src, s.regs nd]
  else
    combineVals m [evalConcOperand .x86_64 abs s src, s.regs nd]

def stepArm64Conc (m : String) (ops : List Operand) (abs : AbsState) (s : ConcState) : ConcState :=
  if m == "stp" then
    match ops with
    | [src1, src2, .mem base idx disp _] =>
      let v1 := evalConcOperand .arm64 abs s src1
      let v2 := evalConcOperand .arm64 abs s src2
      let s1 := stepStoreConc .arm64 abs s v1 (.mem base idx disp 1)
      stepStoreConc .arm64 abs s1 v2 (.mem base idx (disp + 8) 1)
    | _ => s
  else if isStoreMnem .arm64 m then
    match ops with
    | [src, memOp] => stepStoreConc .arm64 abs s (evalConcOperand .arm64 abs s src) memOp
    | _ => s
  else if m == "ldp" || m == "ldpsw" then
    match ops with
    | [.reg d1, .reg d2, .mem base idx disp _] =>
      let v1 := evalConcOperand .arm64 abs s (.mem base idx disp 1)
      let v2 := evalConcOperand .arm64 abs s (.mem base idx (disp + 8) 1)
      writeConcReg .arm64 (writeConcReg .arm64 s d1 v1) d2 v2
    | _ => s
  else if isFlagOnlyMnem .arm64 m then
    let c := combineVals m (ops.map (evalConcOperand .arm64 abs s))
    { s with flags := c == 0 }
  else if isCondSelectMnem .arm64 m then
    match ops with
    | .reg d :: srcs =>
      let c := combineVals m (srcs.map (evalConcOperand .arm64 abs s))
      writeConcReg .arm64 s d (if s.flags then c else c + 1)
    | _ => s
  else
    match ops with
    | .reg d :: srcs =>
      let v := evalArm64AluConc m srcs abs s
      let s' := writeConcReg .arm64 s d v
      if isFlagSettingAlu .arm64 m then { s' with flags := v == 0 } else s'
    | _ => s

def stepX86Conc (m : String) (ops : List Operand) (abs : AbsState) (s : ConcState) : ConcState :=
  if m == "push" || m == "pushq" then
    let newSp := match abs.getRegRaw .x86_64 "rsp" with | .spOff off => off - 8 | _ => -8
    let s1 := writeConcRegRaw .x86_64 s "rsp" (s.regs "rsp" - 8)
    match ops with
    | [src] => writeConcStack s1 newSp (evalConcOperand .x86_64 abs s src)
    | _     => s1
  else if m == "pop" || m == "popq" then
    let curSp := match abs.getRegRaw .x86_64 "rsp" with | .spOff off => off | _ => 0
    let s1 := writeConcRegRaw .x86_64 s "rsp" (s.regs "rsp" + 8)
    match ops with
    | [.reg d] => writeConcReg .x86_64 s1 d (s.stack curSp)
    | _        => s1
  else if isFlagOnlyMnem .x86_64 m then
    let c := combineVals m (ops.map (evalConcOperand .x86_64 abs s))
    { s with flags := c == 0 }
  else if strStartsWith m "set" then
    match ops with
    | [.reg d] => writeConcReg .x86_64 s d (if s.flags then 1 else 0)
    | _        => s
  else if strStartsWith m "cmov" then
    match ops with
    | [src, .reg d] =>
      let sv := evalConcOperand .x86_64 abs s src
      let dv := s.regs (Isa.normalizeReg .x86_64 d)
      writeConcReg .x86_64 s d (if s.flags then sv else dv)
    | _ => s
  else if isLeaMnem m then
    match ops with
    | [.mem base idx disp sc, .reg d] =>
      writeConcReg .x86_64 s d (evalConcMemAddr .x86_64 s base idx disp sc)
    | _ => s
  else if isDivOp .x86_64 m then
    let c := combineVals m (s.regs "rax" :: s.regs "rdx" :: ops.map (evalConcOperand .x86_64 abs s))
    writeConcRegRaw .x86_64 (writeConcRegRaw .x86_64 s "rax" c) "rdx" c
  else
    match ops with
    | [src, .mem b idx disp sc] =>
      let sv :=
        if isStoreMnem .x86_64 m then evalConcOperand .x86_64 abs s src
        else combineVals m [evalConcOperand .x86_64 abs s src,
                            evalConcOperand .x86_64 abs s (.mem b idx disp sc)]
      stepStoreConc .x86_64 abs s sv (.mem b idx disp sc)
    | [src, .reg d] =>
      let nd := Isa.normalizeReg .x86_64 d
      let v := evalX86TwoOpConc m src nd abs s
      let s' := writeConcRegRaw .x86_64 s nd v
      if isFlagSettingAlu .x86_64 m then { s' with flags := v == 0 } else s'
    | [.reg d] =>
      let nd := Isa.normalizeReg .x86_64 d
      let v := combineVals m [s.regs nd]
      let s' := writeConcRegRaw .x86_64 s nd v
      if isFlagSettingAlu .x86_64 m then { s' with flags := v == 0 } else s'
    | [_, src, .reg d] =>
      writeConcReg .x86_64 s d (combineVals m [evalConcOperand .x86_64 abs s src])
    | _ => s

def stepConcState (isa : Isa) (abs : AbsState) (ins : Instr) (s : ConcState) : ConcState :=
  let m := normMnem ins.mnemonic
  if isNopMnem m || isBranchOp isa m || isRetOp isa m then
    s
  else if isCallOp isa m then
    let retReg := match isa with | .x86_64 => "rax" | .arm64 => "x0"
    { writeConcRegRaw isa s retReg 0 with flags := false }
  else
    match isa with
    | .arm64  => stepArm64Conc m ins.operands abs s
    | .x86_64 => stepX86Conc m ins.operands abs s

def stepConc (isa : Isa) (abs : AbsState) (ins : Instr) (s : ConcState) : ConcState × ObsEvent :=
  (stepConcState isa abs ins s, obsOfInstr isa abs ins s)

def execTrace (isa : Isa) (abs : AbsState) : List Instr → ConcState → ConcState × List ObsEvent
  | [], s => (s, [])
  | ins :: rest, s =>
    let (s', ev) := stepConc isa abs ins s
    let (sFinal, evs) := execTrace isa (stepAbs isa ins abs) rest s'
    (sFinal, ev :: evs)

def auditTraceClean (isa : Isa) (abs : AbsState) : List Instr → Bool
  | [] => abs.stackSecret.isEmpty
  | ins :: rest =>
    stepCheckSafe isa ins abs && auditTraceClean isa (stepAbs isa ins abs) rest

/-! ### Helper Lemmas for Non-Interference Proof -/

private theorem list_find_filter_ne {α : Type} (l : List (String × α)) (nr k : String) (hne : (k == nr) = false) :
    (l.filter (fun p => p.1 != nr)).find? (fun p => p.1 == k) = l.find? (fun p => p.1 == k) := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.filter_cons]
    cases h1 : (hd.1 == nr)
    · have hne_hd : (hd.1 != nr) = true := by simp [bne, h1]
      simp only [hne_hd, ↓reduceIte, List.find?_cons]
      cases (hd.1 == k)
      · exact ih
      · rfl
    · have h1eq : hd.1 = nr := eq_of_beq h1
      have hne_k : (hd.1 == k) = false := by
        rw [h1eq]
        cases hbk : (nr == k)
        · rfl
        · have : k = nr := (eq_of_beq hbk).symm
          rw [this, beq_self_eq_true] at hne
          contradiction
      have hne_hd : (hd.1 != nr) = false := by simp [bne, h1]
      simp only [hne_hd, Bool.false_eq_true, ↓reduceIte, List.find?_cons, hne_k]
      exact ih

private theorem getRegRaw_setRegRaw_eq (st : AbsState) (isa : Isa) (nr : String) (v : AbsVal)
    (hnotxzr : (isa == .arm64 && nr == "xzr") = false) :
    (st.setRegRaw isa nr v).getRegRaw isa nr = v := by
  unfold AbsState.setRegRaw AbsState.getRegRaw
  simp only [hnotxzr, Bool.false_eq_true, ↓reduceIte, List.find?_cons, beq_self_eq_true]

private theorem getRegRaw_setRegRaw_ne (st : AbsState) (isa : Isa) (nr k : String) (v : AbsVal)
    (hne : (k == nr) = false) :
    (st.setRegRaw isa nr v).getRegRaw isa k = st.getRegRaw isa k := by
  unfold AbsState.setRegRaw AbsState.getRegRaw
  cases hxzr : (isa == .arm64 && nr == "xzr")
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hk : (isa == .arm64 && k == "xzr")
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hnrk : (nr == k) = false := by
        cases h : (nr == k)
        · rfl
        · have : k = nr := (eq_of_beq h).symm
          rw [this, beq_self_eq_true] at hne
          contradiction
      simp only [List.find?_cons, hnrk]
      rw [list_find_filter_ne st.regs nr k hne]
    · simp only [↓reduceIte]
  · simp only [↓reduceIte]

private theorem lowEquiv_writeRegRaw {isa : Isa} {abs : AbsState} {s1 s2 : ConcState}
    (heq : LowEquiv isa abs s1 s2) (nr : String) (vAbs : AbsVal) (v1 v2 : Int)
    (hval : vAbs.isSecret = false → v1 = v2) :
    LowEquiv isa (abs.setRegRaw isa nr vAbs)
      (writeConcRegRaw isa s1 nr v1) (writeConcRegRaw isa s2 nr v2) := by
  rcases heq with ⟨hregs, hflags, hstack, hpub⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    unfold writeConcRegRaw
    cases hxzr : (isa == .arm64 && nr == "xzr")
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hknr : (k == nr)
      · rw [getRegRaw_setRegRaw_ne abs isa nr k vAbs hknr] at hk
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact hregs k hk
      · have hkeq : k = nr := eq_of_beq hknr
        subst hkeq
        rw [getRegRaw_setRegRaw_eq abs isa k vAbs hxzr] at hk
        simp only [↓reduceIte]
        exact hval hk
    · have hst : abs.setRegRaw isa nr vAbs = abs := by unfold AbsState.setRegRaw; simp [hxzr]
      rw [hst] at hk
      simp only [↓reduceIte]
      exact hregs k hk
  · intro hf
    have hfl : (abs.setRegRaw isa nr vAbs).flagsTaint = abs.flagsTaint := by
      unfold AbsState.setRegRaw; split <;> rfl
    rw [hfl] at hf
    have h1 : (writeConcRegRaw isa s1 nr v1).flags = s1.flags := by unfold writeConcRegRaw; split <;> rfl
    have h2 : (writeConcRegRaw isa s2 nr v2).flags = s2.flags := by unfold writeConcRegRaw; split <;> rfl
    rw [h1, h2]
    exact hflags hf
  · intro off hoff
    have hsl : (abs.setRegRaw isa nr vAbs).isStackSecret off = abs.isStackSecret off := by
      unfold AbsState.setRegRaw AbsState.isStackSecret; split <;> rfl
    rw [hsl] at hoff
    have h1 : (writeConcRegRaw isa s1 nr v1).stack = s1.stack := by unfold writeConcRegRaw; split <;> rfl
    have h2 : (writeConcRegRaw isa s2 nr v2).stack = s2.stack := by unfold writeConcRegRaw; split <;> rfl
    rw [h1, h2]
    exact hstack off hoff
  · intro a
    have h1 : (writeConcRegRaw isa s1 nr v1).pubMem = s1.pubMem := by unfold writeConcRegRaw; split <;> rfl
    have h2 : (writeConcRegRaw isa s2 nr v2).pubMem = s2.pubMem := by unfold writeConcRegRaw; split <;> rfl
    rw [h1, h2]
    exact hpub a

private theorem lowEquiv_writeReg {isa : Isa} {abs : AbsState} {s1 s2 : ConcState}
    (heq : LowEquiv isa abs s1 s2) (r : String) (vAbs : AbsVal) (v1 v2 : Int)
    (hval : vAbs.isSecret = false → v1 = v2) :
    LowEquiv isa (abs.setReg isa r vAbs)
      (writeConcReg isa s1 r v1) (writeConcReg isa s2 r v2) :=
  lowEquiv_writeRegRaw heq (isa.normalizeReg r) vAbs v1 v2 hval

private theorem lowEquiv_setFlags {isa : Isa} {abs : AbsState} {s1 s2 : ConcState}
    (heq : LowEquiv isa abs s1 s2) (taint : Bool) (f1 f2 : Bool)
    (hf : taint = false → f1 = f2) :
    LowEquiv isa { abs with flagsTaint := taint } { s1 with flags := f1 } { s2 with flags := f2 } := by
  rcases heq with ⟨hregs, _, hstack, hpub⟩
  exact ⟨hregs, hf, hstack, hpub⟩

private theorem list_elem_cons_int (x a : Int) (l : List Int) :
    (a :: l).contains x = (x == a || l.contains x) := by
  simp only [List.contains, List.elem]
  cases (x == a) <;> rfl

private theorem list_contains_filter_ne (l : List Int) (slot off : Int) :
    (l.filter (· != slot)).contains off = ((off != slot) && l.contains off) := by
  induction l with
  | nil => simp only [List.filter_nil, List.contains_nil, Bool.and_false]
  | cons hd tl ih =>
    simp only [List.filter_cons]
    cases h : (hd != slot)
    · have hdeq : hd = slot := by
        cases hbeq : (hd == slot)
        · simp [bne, hbeq] at h
        · exact eq_of_beq hbeq
      rw [hdeq]
      simp only [Bool.false_eq_true, ↓reduceIte, ih, list_elem_cons_int]
      cases hos : (off == slot)
      · simp only [bne, hos, Bool.not_false, Bool.true_and, Bool.false_or]
      · simp only [bne, hos, Bool.not_true, Bool.false_and]
    · simp only [↓reduceIte, list_elem_cons_int, ih]
      cases hoh : (off == hd)
      · simp only [Bool.false_or]
      · have hoeq : off = hd := eq_of_beq hoh
        rw [hoeq, h]
        simp only [Bool.true_or, Bool.true_and]

private theorem lowEquiv_markStackSecret {isa : Isa} {abs : AbsState} {s1 s2 : ConcState}
    (heq : LowEquiv isa abs s1 s2) (slot : Int) (v1 v2 : Int) :
    LowEquiv isa (abs.markStackSecret slot)
      (writeConcStack s1 slot v1) (writeConcStack s2 slot v2) := by
  rcases heq with ⟨hregs, hflags, hstack, hpub⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro nr hnr
    have hregs' : (abs.markStackSecret slot).regs = abs.regs := by
      unfold AbsState.markStackSecret; split <;> rfl
    have hget : (abs.markStackSecret slot).getRegRaw isa nr = abs.getRegRaw isa nr := by
      unfold AbsState.getRegRaw; rw [hregs']
    rw [hget] at hnr
    exact hregs nr hnr
  · intro hf
    have : (abs.markStackSecret slot).flagsTaint = abs.flagsTaint := by
      unfold AbsState.markStackSecret; split <;> rfl
    rw [this] at hf
    exact hflags hf
  · intro off hoff
    unfold writeConcStack
    simp only
    cases hos : (off == slot)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply hstack off
      unfold AbsState.markStackSecret AbsState.isStackSecret at hoff
      split at hoff
      · exact hoff
      · rw [list_elem_cons_int] at hoff
        simp only [hos, Bool.false_or] at hoff
        exact hoff
    · have hoeq : off = slot := eq_of_beq hos
      subst hoeq
      unfold AbsState.markStackSecret AbsState.isStackSecret at hoff
      split at hoff
      · rename_i hmem
        rw [hmem] at hoff
        contradiction
      · rw [list_elem_cons_int, beq_self_eq_true] at hoff
        simp only [Bool.true_or, Bool.true_eq_false] at hoff
  · exact hpub

private theorem lowEquiv_clearStackSecret {isa : Isa} {abs : AbsState} {s1 s2 : ConcState}
    (heq : LowEquiv isa abs s1 s2) (slot : Int) (v : Int) :
    LowEquiv isa (abs.clearStackSecret slot)
      (writeConcStack s1 slot v) (writeConcStack s2 slot v) := by
  rcases heq with ⟨hregs, hflags, hstack, hpub⟩
  refine ⟨hregs, hflags, ?_, hpub⟩
  intro off hoff
  unfold writeConcStack
  simp only
  cases hos : (off == slot)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply hstack off
    unfold AbsState.clearStackSecret AbsState.isStackSecret at hoff
    rw [list_contains_filter_ne] at hoff
    simp only [bne, hos, Bool.not_false, Bool.true_and] at hoff
    exact hoff
  · simp only [↓reduceIte]

private theorem evalConcMemAddr_eq {isa : Isa} {abs : AbsState} {s1 s2 : ConcState}
    (heq : LowEquiv isa abs s1 s2) (base : String) (idx : Option String) (disp : Int) (scale : Nat)
    (hb : (abs.getReg isa base).isSecret = false)
    (hi : ∀ ir : String, idx = some ir → (abs.getReg isa ir).isSecret = false) :
    evalConcMemAddr isa s1 base idx disp scale = evalConcMemAddr isa s2 base idx disp scale := by
  unfold evalConcMemAddr
  have h1 : s1.regs (isa.normalizeReg base) = s2.regs (isa.normalizeReg base) := heq.1 _ hb
  cases idx with
  | none => simp only [h1]
  | some ir =>
    have h2 : s1.regs (isa.normalizeReg ir) = s2.regs (isa.normalizeReg ir) := heq.1 _ (hi ir rfl)
    simp only [h1, h2]

private theorem evalConcOperand_eq {isa : Isa} {abs : AbsState} {s1 s2 : ConcState}
    (heq : LowEquiv isa abs s1 s2) (op : Operand)
    (hpub : (evalAbsOperand isa abs op).isSecret = false) :
    evalConcOperand isa abs s1 op = evalConcOperand isa abs s2 op := by
  cases op with
  | reg r => exact heq.1 (isa.normalizeReg r) hpub
  | imm _ => rfl
  | label _ _ => rfl
  | mem base idx disp scale =>
    unfold evalAbsOperand at hpub
    dsimp only at hpub
    have hb_hi : ((abs.getReg isa base).isSecret ||
                  (match idx with | some ir => abs.getReg isa ir | none => .pub).isSecret) = false := by
      cases h : ((abs.getReg isa base).isSecret ||
                 (match idx with | some ir => abs.getReg isa ir | none => .pub).isSecret)
      · rfl
      · rw [h] at hpub
        simp only [↓reduceIte, AbsVal.isSecret, Bool.true_eq_false] at hpub
    have hb : (abs.getReg isa base).isSecret = false := (Bool.or_eq_false_iff.mp hb_hi).1
    have hi_b : (match idx with | some ir => abs.getReg isa ir | none => .pub).isSecret = false :=
      (Bool.or_eq_false_iff.mp hb_hi).2
    have hi : ∀ ir : String, idx = some ir → (abs.getReg isa ir).isSecret = false := by
      intro ir hir
      rw [hir] at hi_b
      exact hi_b
    have haddr := evalConcMemAddr_eq heq base idx disp scale hb hi
    unfold evalConcOperand
    dsimp only
    rw [haddr]
    rw [hb_hi] at hpub
    simp only [Bool.false_eq_true, ↓reduceIte] at hpub
    cases hbv : abs.getReg isa base with
    | objPtr i o =>
      rw [hbv] at hpub
      simp only [AbsVal.isSecret, Bool.true_eq_false] at hpub
    | spOff off =>
      rw [hbv] at hpub
      dsimp only at hpub
      have hslot : abs.isStackSecret (off + disp) = false := by
        cases hs : abs.isStackSecret (off + disp)
        · rfl
        · rw [hs] at hpub
          simp only [↓reduceIte, AbsVal.isSecret, Bool.true_eq_false] at hpub
      exact heq.2.2.1 (off + disp) hslot
    | pub => exact heq.2.2.2 _
    | pubZero => exact heq.2.2.2 _
    | sec =>
      rw [hbv] at hb
      simp only [AbsVal.isSecret, Bool.true_eq_false] at hb

private theorem map_evalConcOperand_eq {isa : Isa} {abs : AbsState} {s1 s2 : ConcState}
    (heq : LowEquiv isa abs s1 s2) (ops : List Operand)
    (hpub : ops.any (fun op => (evalAbsOperand isa abs op).isSecret) = false) :
    ops.map (evalConcOperand isa abs s1) = ops.map (evalConcOperand isa abs s2) := by
  induction ops with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at hpub
    simp only [List.map_cons, evalConcOperand_eq heq hd hpub.1, ih hpub.2]

private theorem lowEquiv_stepStore {isa : Isa} {abs : AbsState} {s1 s2 : ConcState}
    (heq : LowEquiv isa abs s1 s2) (mnem : String) (vAbs : AbsVal) (v1 v2 : Int) (memOp : Operand)
    (hval : vAbs.isSecret = false → v1 = v2) :
    LowEquiv isa (stepStoreAbs isa mnem vAbs memOp abs).1
      (stepStoreConc isa abs s1 v1 memOp) (stepStoreConc isa abs s2 v2 memOp) := by
  cases memOp with
  | reg _ | imm _ | label _ _ => exact heq
  | mem base idx disp sc =>
    unfold stepStoreAbs stepStoreConc
    simp only
    cases hiv : (match idx with | some ir => abs.getReg isa ir | none => .pub).isSecret
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hbv : abs.getReg isa base with
      | spOff spBase =>
        simp only
        cases hsec : vAbs.isSecret
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hval hsec]
          exact lowEquiv_clearStackSecret heq (spBase + disp) v2
        · simp only [↓reduceIte]
          exact lowEquiv_markStackSecret heq (spBase + disp) v1 v2
      | objPtr objId objBase =>
        simp only
        split
        · exact heq
        · exact heq
      | pub | pubZero | sec => exact heq
    · simp only [↓reduceIte]
      exact heq

private theorem stepStoreAbs_regs (isa : Isa) (mnem : String) (vAbs : AbsVal) (memOp : Operand) (st : AbsState) :
    (stepStoreAbs isa mnem vAbs memOp st).1.regs = st.regs := by
  cases memOp with
  | reg _ | imm _ | label _ _ => rfl
  | mem base idx disp sc =>
    unfold stepStoreAbs
    simp only
    cases (match idx with | some ir => st.getReg isa ir | none => .pub).isSecret
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases st.getReg isa base with
      | spOff _ =>
        simp only
        cases vAbs.isSecret
        · rfl
        · simp only [↓reduceIte]; unfold AbsState.markStackSecret; split <;> rfl
      | objPtr _ _ =>
        simp only
        cases isZeroStore isa mnem vAbs.isZero <;> rfl
      | pub | pubZero | sec => rfl
    · rfl

private theorem joinVal_isSecret_false {a b : AbsVal} (h : (joinVal a b).isSecret = false) :
    a.isSecret = false ∧ b.isSecret = false := by
  cases a <;> cases b <;> simp [joinVal, AbsVal.isSecret] at h ⊢

private theorem evalArm64Alu_eq {abs : AbsState} {s1 s2 : ConcState}
    (heq : LowEquiv .arm64 abs s1 s2) (m : String) (srcs : List Operand)
    (hsec : (evalArm64AluAbs m srcs abs).isSecret = false) :
    evalArm64AluConc m srcs abs s1 = evalArm64AluConc m srcs abs s2 := by
  unfold evalArm64AluAbs at hsec
  unfold evalArm64AluConc
  split
  · rename_i src
    exact evalConcOperand_eq heq src hsec
  · rfl
  · rename_i src k
    have hsrc : (abs.getReg .arm64 src).isSecret = false := by
      cases hv : abs.getReg .arm64 src <;> simp [hv, AbsVal.isSecret] at hsec ⊢
    rw [heq.1 (Isa.normalizeReg .arm64 src) hsrc]
  · rename_i src k
    have hsrc : (abs.getReg .arm64 src).isSecret = false := by
      cases hv : abs.getReg .arm64 src <;> simp [hv, AbsVal.isSecret] at hsec ⊢
    rw [heq.1 (Isa.normalizeReg .arm64 src) hsrc]
  · rename_i r1 r2
    simp only at hsec
    cases hsame : (Isa.normalizeReg .arm64 r1 == Isa.normalizeReg .arm64 r2)
    · rw [hsame] at hsec
      simp only [Bool.false_eq_true, ↓reduceIte] at hsec ⊢
      have hboth : ((abs.getReg .arm64 r1).isSecret || (abs.getReg .arm64 r2).isSecret) = false := by
        cases hb : ((abs.getReg .arm64 r1).isSecret || (abs.getReg .arm64 r2).isSecret)
        · rfl
        · rw [hb] at hsec; simp only [↓reduceIte, AbsVal.isSecret, Bool.true_eq_false] at hsec
      simp only [Bool.or_eq_false_iff] at hboth
      rw [heq.1 _ hboth.1, heq.1 _ hboth.2]
    · simp only [↓reduceIte]
  · have hpub : srcs.any (fun op => (evalAbsOperand .arm64 abs op).isSecret) = false := by
      cases hb : srcs.any (fun op => (evalAbsOperand .arm64 abs op).isSecret)
      · rfl
      · rw [hb] at hsec; simp only [↓reduceIte, AbsVal.isSecret, Bool.true_eq_false] at hsec
    rw [map_evalConcOperand_eq heq srcs hpub]

private theorem evalX86TwoOp_fallback {abs : AbsState} {s1 s2 : ConcState}
    (heq : LowEquiv .x86_64 abs s1 s2) (m : String) (op : Operand) (nd : String)
    (hsec : (if (evalAbsOperand .x86_64 abs op).isSecret || (abs.getRegRaw .x86_64 nd).isSecret
             then AbsVal.sec else AbsVal.pub).isSecret = false) :
    combineVals m [evalConcOperand .x86_64 abs s1 op, s1.regs nd] =
    combineVals m [evalConcOperand .x86_64 abs s2 op, s2.regs nd] := by
  have hb : ((evalAbsOperand .x86_64 abs op).isSecret || (abs.getRegRaw .x86_64 nd).isSecret) = false := by
    cases h : ((evalAbsOperand .x86_64 abs op).isSecret || (abs.getRegRaw .x86_64 nd).isSecret)
    · rfl
    · rw [h] at hsec; simp only [↓reduceIte, AbsVal.isSecret, Bool.true_eq_false] at hsec
  simp only [Bool.or_eq_false_iff] at hb
  rw [evalConcOperand_eq heq op hb.1, heq.1 nd hb.2]

private theorem evalX86TwoOp_eq {abs : AbsState} {s1 s2 : ConcState}
    (heq : LowEquiv .x86_64 abs s1 s2) (m : String) (src : Operand) (nd : String)
    (hsec : (evalX86TwoOpAbs m src nd abs).isSecret = false) :
    evalX86TwoOpConc m src nd abs s1 = evalX86TwoOpConc m src nd abs s2 := by
  unfold evalX86TwoOpAbs at hsec
  unfold evalX86TwoOpConc
  cases hmov : isX86MovMnem m
  · rw [hmov] at hsec
    simp only [Bool.false_eq_true, ↓reduceIte] at hsec ⊢
    cases hxor : isX86XorMnem m
    · rw [hxor] at hsec
      simp only [Bool.false_eq_true, ↓reduceIte] at hsec ⊢
      cases hsub : isX86SubMnem m
      · rw [hsub] at hsec
        simp only [Bool.false_eq_true, ↓reduceIte] at hsec ⊢
        cases hadd : isX86AddMnem m
        · rw [hadd] at hsec
          simp only [Bool.false_eq_true, ↓reduceIte] at hsec ⊢
          exact evalX86TwoOp_fallback heq m src nd hsec
        · rw [hadd] at hsec
          simp only [↓reduceIte] at hsec ⊢
          cases src with
          | imm k =>
            dsimp only at hsec ⊢
            have hd : (abs.getRegRaw .x86_64 nd).isSecret = false := by
              cases h : abs.getRegRaw .x86_64 nd <;> simp [h, AbsVal.isSecret] at hsec ⊢
            rw [heq.1 nd hd]
          | reg sr => exact evalX86TwoOp_fallback heq m (.reg sr) nd hsec
          | mem b idx d sc => exact evalX86TwoOp_fallback heq m (.mem b idx d sc) nd hsec
          | label t a => exact evalX86TwoOp_fallback heq m (.label t a) nd hsec
      · rw [hsub] at hsec
        simp only [↓reduceIte] at hsec ⊢
        cases src with
        | imm k =>
          dsimp only at hsec ⊢
          have hd : (abs.getRegRaw .x86_64 nd).isSecret = false := by
            cases h : abs.getRegRaw .x86_64 nd <;> simp [h, AbsVal.isSecret] at hsec ⊢
          rw [heq.1 nd hd]
        | reg sr =>
          dsimp only at hsec ⊢
          cases hsame : (Isa.normalizeReg .x86_64 sr == nd)
          · rw [hsame] at hsec
            simp only [Bool.false_eq_true, ↓reduceIte] at hsec ⊢
            have hb : ((abs.getReg .x86_64 sr).isSecret || (abs.getRegRaw .x86_64 nd).isSecret) = false := by
              cases h : ((abs.getReg .x86_64 sr).isSecret || (abs.getRegRaw .x86_64 nd).isSecret)
              · rfl
              · rw [h] at hsec; simp only [↓reduceIte, AbsVal.isSecret, Bool.true_eq_false] at hsec
            simp only [Bool.or_eq_false_iff] at hb
            rw [heq.1 _ hb.1, heq.1 nd hb.2]
          · simp only [↓reduceIte]
        | mem b idx d sc => exact evalX86TwoOp_fallback heq m (.mem b idx d sc) nd hsec
        | label t a => exact evalX86TwoOp_fallback heq m (.label t a) nd hsec
    · rw [hxor] at hsec
      simp only [↓reduceIte] at hsec ⊢
      cases src with
      | reg sr =>
        dsimp only at hsec ⊢
        cases hsame : (Isa.normalizeReg .x86_64 sr == nd)
        · rw [hsame] at hsec
          simp only [Bool.false_eq_true, ↓reduceIte] at hsec ⊢
          have hb : ((abs.getReg .x86_64 sr).isSecret || (abs.getRegRaw .x86_64 nd).isSecret) = false := by
            cases h : ((abs.getReg .x86_64 sr).isSecret || (abs.getRegRaw .x86_64 nd).isSecret)
            · rfl
            · rw [h] at hsec; simp only [↓reduceIte, AbsVal.isSecret, Bool.true_eq_false] at hsec
          simp only [Bool.or_eq_false_iff] at hb
          rw [heq.1 _ hb.1, heq.1 nd hb.2]
        · simp only [↓reduceIte]
      | imm k => exact evalX86TwoOp_fallback heq m (.imm k) nd hsec
      | mem b idx d sc => exact evalX86TwoOp_fallback heq m (.mem b idx d sc) nd hsec
      | label t a => exact evalX86TwoOp_fallback heq m (.label t a) nd hsec
  · rw [hmov] at hsec
    simp only [↓reduceIte] at hsec ⊢
    exact evalConcOperand_eq heq src hsec

private theorem stepArm64_preserves_lowEquiv {abs : AbsState} {s1 s2 : ConcState}
    (heq : LowEquiv .arm64 abs s1 s2) (m : String) (ops : List Operand) :
    LowEquiv .arm64 (stepArm64Abs m ops abs).1 (stepArm64Conc m ops abs s1) (stepArm64Conc m ops abs s2) := by
  unfold stepArm64Abs stepArm64Conc
  cases hstp : (m == "stp")
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hst : isStoreMnem .arm64 m
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hldp : (m == "ldp" || m == "ldpsw")
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hfl : isFlagOnlyMnem .arm64 m
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases hcs : isCondSelectMnem .arm64 m
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases ops with
            | nil => exact heq
            | cons hd srcs =>
              cases hd with
              | reg d =>
                dsimp only
                have hres := evalArm64Alu_eq heq m srcs
                have hw := lowEquiv_writeReg heq d (evalArm64AluAbs m srcs abs)
                  (evalArm64AluConc m srcs abs s1) (evalArm64AluConc m srcs abs s2) hres
                cases hfa : isFlagSettingAlu .arm64 m
                · simp only [Bool.false_eq_true, ↓reduceIte]; exact hw
                · simp only [↓reduceIte]
                  apply lowEquiv_setFlags hw
                  intro hf
                  rw [hres hf]
              | imm _ | mem _ _ _ _ | label _ _ => exact heq
          · simp only [↓reduceIte]
            cases ops with
            | nil => exact heq
            | cons hd srcs =>
              cases hd with
              | reg d =>
                dsimp only
                apply lowEquiv_writeReg heq d
                intro hsec
                have hboth : (abs.flagsTaint || srcs.any (fun op => (evalAbsOperand .arm64 abs op).isSecret)) = false := by
                  cases hb : (abs.flagsTaint || srcs.any (fun op => (evalAbsOperand .arm64 abs op).isSecret))
                  · rfl
                  · rw [hb] at hsec; simp only [↓reduceIte, AbsVal.isSecret, Bool.true_eq_false] at hsec
                simp only [Bool.or_eq_false_iff] at hboth
                rw [heq.2.1 hboth.1, map_evalConcOperand_eq heq srcs hboth.2]
              | imm _ | mem _ _ _ _ | label _ _ => exact heq
        · simp only [↓reduceIte]
          apply lowEquiv_setFlags heq
          intro hpub
          rw [map_evalConcOperand_eq heq ops hpub]
      · simp only [↓reduceIte]
        cases ops with
        | nil => exact heq
        | cons op1 r1 =>
          cases op1 <;> cases r1 <;> try exact heq
          rename_i d1 op2 r2
          cases op2 <;> cases r2 <;> try exact heq
          rename_i d2 op3 r3
          cases op3 <;> cases r3 <;> try exact heq
          dsimp only
          rename_i base idx disp sc
          have h1 := lowEquiv_writeReg heq d1 (evalAbsOperand .arm64 abs (.mem base idx disp 1))
            (evalConcOperand .arm64 abs s1 (.mem base idx disp 1))
            (evalConcOperand .arm64 abs s2 (.mem base idx disp 1))
            (evalConcOperand_eq heq (.mem base idx disp 1))
          exact lowEquiv_writeReg h1 d2 (evalAbsOperand .arm64 abs (.mem base idx (disp + 8) 1))
            (evalConcOperand .arm64 abs s1 (.mem base idx (disp + 8) 1))
            (evalConcOperand .arm64 abs s2 (.mem base idx (disp + 8) 1))
            (evalConcOperand_eq heq (.mem base idx (disp + 8) 1))
    · simp only [↓reduceIte]
      cases ops with
      | nil => exact heq
      | cons src r1 =>
        cases r1 with
        | nil => exact heq
        | cons memOp r2 =>
          cases r2 with
          | cons _ _ => exact heq
          | nil =>
            exact lowEquiv_stepStore heq m (evalAbsOperand .arm64 abs src)
              (evalConcOperand .arm64 abs s1 src) (evalConcOperand .arm64 abs s2 src)
              memOp (evalConcOperand_eq heq src)
  · simp only [↓reduceIte]
    cases ops with
    | nil => exact heq
    | cons src1 r1 =>
      cases r1 with
      | nil => exact heq
      | cons src2 r2 =>
        cases r2 with
        | nil => exact heq
        | cons op3 r3 =>
          cases op3 <;> cases r3 <;> try exact heq
          dsimp only
          rename_i base idx disp sc
          have h1 := lowEquiv_stepStore heq "str" (evalAbsOperand .arm64 abs src1)
            (evalConcOperand .arm64 abs s1 src1) (evalConcOperand .arm64 abs s2 src1)
            (.mem base idx disp 1) (evalConcOperand_eq heq src1)
          have hgetEq : ∀ r, (stepStoreAbs .arm64 "str" (evalAbsOperand .arm64 abs src1) (.mem base idx disp 1) abs).1.getReg .arm64 r = abs.getReg .arm64 r := by
            intro r
            unfold AbsState.getReg AbsState.getRegRaw
            rw [stepStoreAbs_regs]
          have h2 := lowEquiv_stepStore h1 "str" (evalAbsOperand .arm64 abs src2)
            (evalConcOperand .arm64 abs s1 src2) (evalConcOperand .arm64 abs s2 src2)
            (.mem base idx (disp + 8) 1) (evalConcOperand_eq heq src2)
          have hconcEq : ∀ s v,
              stepStoreConc .arm64 (stepStoreAbs .arm64 "str" (evalAbsOperand .arm64 abs src1) (.mem base idx disp 1) abs).1 s v (.mem base idx (disp + 8) 1) =
              stepStoreConc .arm64 abs s v (.mem base idx (disp + 8) 1) := by
            intro s v
            unfold stepStoreConc
            simp only [hgetEq]
          rw [hconcEq, hconcEq] at h2
          exact h2

private theorem lowEquiv_x86_threeOp {abs : AbsState} {s1 s2 : ConcState}
    (heq : LowEquiv .x86_64 abs s1 s2) (m : String) (src : Operand) (d : String) :
    LowEquiv .x86_64
      (abs.setReg .x86_64 d (if (evalAbsOperand .x86_64 abs src).isSecret then .sec else .pub))
      (writeConcReg .x86_64 s1 d (combineVals m [evalConcOperand .x86_64 abs s1 src]))
      (writeConcReg .x86_64 s2 d (combineVals m [evalConcOperand .x86_64 abs s2 src])) := by
  apply lowEquiv_writeReg heq d
  intro hsec
  have hs : (evalAbsOperand .x86_64 abs src).isSecret = false := by
    cases h : (evalAbsOperand .x86_64 abs src).isSecret
    · rfl
    · rw [h] at hsec; simp only [↓reduceIte, AbsVal.isSecret, Bool.true_eq_false] at hsec
  rw [evalConcOperand_eq heq src hs]

private theorem stepX86_preserves_lowEquiv {abs : AbsState} {s1 s2 : ConcState}
    (heq : LowEquiv .x86_64 abs s1 s2) (m : String) (ops : List Operand) :
    LowEquiv .x86_64 (stepX86Abs m ops abs).1 (stepX86Conc m ops abs s1) (stepX86Conc m ops abs s2) := by
  unfold stepX86Abs stepX86Conc
  cases hpush : (m == "push" || m == "pushq")
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hpop : (m == "pop" || m == "popq")
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hfl : isFlagOnlyMnem .x86_64 m
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hset : strStartsWith m "set"
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases hcmov : strStartsWith m "cmov"
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases hlea : isLeaMnem m
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases hdiv : isDivOp .x86_64 m
              · simp only [Bool.false_eq_true, ↓reduceIte]
                cases ops with
                | nil => exact heq
                | cons op1 r1 =>
                  cases r1 with
                  | nil =>
                    cases op1 with
                    | reg d =>
                      dsimp only
                      let nd := Isa.normalizeReg .x86_64 d
                      have hv : (if (abs.getRegRaw .x86_64 nd).isSecret then AbsVal.sec else AbsVal.pub).isSecret = false →
                                combineVals m [s1.regs nd] = combineVals m [s2.regs nd] := by
                        intro hsec
                        have hd : (abs.getRegRaw .x86_64 nd).isSecret = false := by
                          cases h : (abs.getRegRaw .x86_64 nd).isSecret
                          · rfl
                          · rw [h] at hsec; simp only [↓reduceIte, AbsVal.isSecret, Bool.true_eq_false] at hsec
                        rw [heq.1 nd hd]
                      have hw := lowEquiv_writeRegRaw heq nd _ _ _ hv
                      cases hfa : isFlagSettingAlu .x86_64 m
                      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hw
                      · simp only [↓reduceIte]
                        apply lowEquiv_setFlags hw
                        intro hf
                        rw [hv hf]
                    | imm _ | mem _ _ _ _ | label _ _ => exact heq
                  | cons op2 r2 =>
                    cases r2 with
                    | nil =>
                      cases op2 with
                      | mem b idx disp sc =>
                        dsimp only
                        apply lowEquiv_stepStore heq m
                        intro hsec
                        cases hsm : isStoreMnem .x86_64 m
                        · rw [hsm] at hsec
                          simp only [Bool.false_eq_true, ↓reduceIte] at hsec ⊢
                          have hj := joinVal_isSecret_false hsec
                          rw [evalConcOperand_eq heq op1 hj.1, evalConcOperand_eq heq (.mem b idx disp sc) hj.2]
                        · rw [hsm] at hsec
                          simp only [↓reduceIte] at hsec ⊢
                          exact evalConcOperand_eq heq op1 hsec
                      | reg d =>
                        dsimp only
                        let nd := Isa.normalizeReg .x86_64 d
                        have hv := evalX86TwoOp_eq heq m op1 nd
                        have hw := lowEquiv_writeRegRaw heq nd (evalX86TwoOpAbs m op1 nd abs)
                          (evalX86TwoOpConc m op1 nd abs s1) (evalX86TwoOpConc m op1 nd abs s2) hv
                        cases hfa : isFlagSettingAlu .x86_64 m
                        · simp only [Bool.false_eq_true, ↓reduceIte]; exact hw
                        · simp only [↓reduceIte]
                          apply lowEquiv_setFlags hw
                          intro hf
                          rw [hv hf]
                      | imm _ | label _ _ => exact heq
                    | cons op3 r3 =>
                      cases op2 <;> cases op3 <;> cases r3 <;> try exact heq
                      all_goals (rename_i d; exact lowEquiv_x86_threeOp heq m _ d)
              · simp only [↓reduceIte]
                have hc : (if (abs.getRegRaw .x86_64 "rax").isSecret || (abs.getRegRaw .x86_64 "rdx").isSecret ||
                              ops.any (fun op => (evalAbsOperand .x86_64 abs op).isSecret)
                           then AbsVal.sec else AbsVal.pub).isSecret = false →
                          combineVals m (s1.regs "rax" :: s1.regs "rdx" :: ops.map (evalConcOperand .x86_64 abs s1)) =
                          combineVals m (s2.regs "rax" :: s2.regs "rdx" :: ops.map (evalConcOperand .x86_64 abs s2)) := by
                  intro hsec
                  have hall : ((abs.getRegRaw .x86_64 "rax").isSecret || (abs.getRegRaw .x86_64 "rdx").isSecret ||
                               ops.any (fun op => (evalAbsOperand .x86_64 abs op).isSecret)) = false := by
                    cases hb : ((abs.getRegRaw .x86_64 "rax").isSecret || (abs.getRegRaw .x86_64 "rdx").isSecret ||
                                ops.any (fun op => (evalAbsOperand .x86_64 abs op).isSecret))
                    · rfl
                    · rw [hb] at hsec; simp only [↓reduceIte, AbsVal.isSecret, Bool.true_eq_false] at hsec
                  simp only [Bool.or_eq_false_iff] at hall
                  rw [heq.1 "rax" hall.1.1, heq.1 "rdx" hall.1.2, map_evalConcOperand_eq heq ops hall.2]
                have h1 := lowEquiv_writeRegRaw heq "rax" _ _ _ hc
                exact lowEquiv_writeRegRaw h1 "rdx" _ _ _ hc
            · simp only [↓reduceIte]
              cases ops with
              | nil => exact heq
              | cons op1 r1 =>
                cases op1 <;> cases r1 <;> try exact heq
                rename_i base idx disp sc op2 r2
                cases op2 <;> cases r2 <;> try exact heq
                dsimp only
                rename_i d
                apply lowEquiv_writeReg heq d
                intro hsec
                have hbi : ((abs.getReg .x86_64 base).isSecret ||
                            (match idx with | some ir => abs.getReg .x86_64 ir | none => .pub).isSecret) = false := by
                  cases hb : ((abs.getReg .x86_64 base).isSecret ||
                              (match idx with | some ir => abs.getReg .x86_64 ir | none => .pub).isSecret)
                  · rfl
                  · rw [hb] at hsec; simp only [↓reduceIte, AbsVal.isSecret, Bool.true_eq_false] at hsec
                have hb1 : (abs.getReg .x86_64 base).isSecret = false := (Bool.or_eq_false_iff.mp hbi).1
                have hi_b : (match idx with | some ir => abs.getReg .x86_64 ir | none => .pub).isSecret = false :=
                  (Bool.or_eq_false_iff.mp hbi).2
                have hi : ∀ ir : String, idx = some ir → (abs.getReg .x86_64 ir).isSecret = false := by
                  intro ir hir; rw [hir] at hi_b; exact hi_b
                exact evalConcMemAddr_eq heq base idx disp sc hb1 hi
          · simp only [↓reduceIte]
            cases ops with
            | nil => exact heq
            | cons src r1 =>
              cases r1 with
              | nil => exact heq
              | cons op2 r2 =>
                cases op2 <;> cases r2 <;> try exact heq
                dsimp only
                rename_i d
                apply lowEquiv_writeReg heq d
                intro hsec
                have hall : (abs.flagsTaint || (evalAbsOperand .x86_64 abs src).isSecret || (abs.getReg .x86_64 d).isSecret) = false := by
                  cases hb : (abs.flagsTaint || (evalAbsOperand .x86_64 abs src).isSecret || (abs.getReg .x86_64 d).isSecret)
                  · rfl
                  · rw [hb] at hsec; simp only [↓reduceIte, AbsVal.isSecret, Bool.true_eq_false] at hsec
                simp only [Bool.or_eq_false_iff] at hall
                rw [heq.2.1 hall.1.1, evalConcOperand_eq heq src hall.1.2, heq.1 (Isa.normalizeReg .x86_64 d) hall.2]
        · simp only [↓reduceIte]
          cases ops with
          | nil => exact heq
          | cons op1 r1 =>
            cases op1 <;> cases r1 <;> try exact heq
            dsimp only
            rename_i d
            apply lowEquiv_writeReg heq d
            intro hsec
            have hf : abs.flagsTaint = false := by
              cases hb : abs.flagsTaint
              · rfl
              · rw [hb] at hsec; simp only [↓reduceIte, AbsVal.isSecret, Bool.true_eq_false] at hsec
            rw [heq.2.1 hf]
      · simp only [↓reduceIte]
        apply lowEquiv_setFlags heq
        intro hpub
        rw [map_evalConcOperand_eq heq ops hpub]
    · simp only [↓reduceIte]
      have hrsp : (match abs.getRegRaw .x86_64 "rsp" with
        | .spOff off => AbsVal.spOff (off + 8) | .sec => .sec | _ => .pub).isSecret = false →
        s1.regs "rsp" + 8 = s2.regs "rsp" + 8 := by
        intro hsec
        have hr : (abs.getRegRaw .x86_64 "rsp").isSecret = false := by
          cases hv : abs.getRegRaw .x86_64 "rsp" <;> simp [hv, AbsVal.isSecret] at hsec ⊢
        rw [heq.1 "rsp" hr]
      have h1 := lowEquiv_writeRegRaw heq "rsp" _ _ _ hrsp
      cases ops with
      | nil => exact h1
      | cons op1 r1 =>
        cases op1 <;> cases r1 <;> try exact h1
        dsimp only
        rename_i d
        apply lowEquiv_writeReg h1 d
        intro hsec
        have hslot : abs.isStackSecret (match abs.getRegRaw .x86_64 "rsp" with | .spOff off => off | _ => 0) = false := by
          cases hs : abs.isStackSecret (match abs.getRegRaw .x86_64 "rsp" with | .spOff off => off | _ => 0)
          · rfl
          · rw [hs] at hsec; simp only [↓reduceIte, AbsVal.isSecret, Bool.true_eq_false] at hsec
        exact heq.2.2.1 _ hslot
  · simp only [↓reduceIte]
    have hrsp : (match abs.getRegRaw .x86_64 "rsp" with
      | .spOff off => AbsVal.spOff (off - 8) | .sec => .sec | _ => .pub).isSecret = false →
      s1.regs "rsp" - 8 = s2.regs "rsp" - 8 := by
      intro hsec
      have hr : (abs.getRegRaw .x86_64 "rsp").isSecret = false := by
        cases hv : abs.getRegRaw .x86_64 "rsp" <;> simp [hv, AbsVal.isSecret] at hsec ⊢
      rw [heq.1 "rsp" hr]
    have h1 := lowEquiv_writeRegRaw heq "rsp" _ _ _ hrsp
    cases ops with
    | nil => exact h1
    | cons src r1 =>
      cases r1 with
      | cons _ _ => exact h1
      | nil =>
        dsimp only
        cases hsec : (evalAbsOperand .x86_64 abs src).isSecret
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [evalConcOperand_eq heq src hsec]
          exact lowEquiv_clearStackSecret h1 _ _
        · simp only [↓reduceIte]
          exact lowEquiv_markStackSecret h1 _ _ _

private theorem obsOfInstr_eq {isa : Isa} {abs : AbsState} {ins : Instr} {s1 s2 : ConcState}
    (hsafe : stepCheckSafe isa ins abs = true)
    (heq : LowEquiv isa abs s1 s2) :
    obsOfInstr isa abs ins s1 = obsOfInstr isa abs ins s2 := by
  unfold stepCheckSafe at hsafe
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsafe
  rcases hsafe with ⟨⟨hbr, haddr⟩, hdoit⟩
  unfold obsOfInstr
  cases hcb : isCondBranchOp isa ins.mnemonic
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hmem : (!isNopMnem ins.mnemonic && !isLeaMnem ins.mnemonic &&
                  ins.operands.any (fun op => match op with | .mem _ _ _ _ => true | _ => false))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hnd : (!isBranchOp isa ins.mnemonic && !isCallOp isa ins.mnemonic &&
                   !isRetOp isa ins.mnemonic &&
                   (!(isTimingSafeOp isa ins.mnemonic) || hasSimdOperand isa ins))
      · simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte]
        congr 1
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnd
        unfold instrIsNonDoitViolation at hdoit
        rw [hnd.1.1.1, hnd.1.1.2, hnd.1.2] at hdoit
        simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hdoit
        have hnotouch : instrTouchesSecret isa ins abs = false := by
          cases ht : instrTouchesSecret isa ins abs
          · rfl
          · rw [ht] at hdoit
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdoit
            rw [hnd.2] at hdoit
            contradiction
        unfold instrTouchesSecret at hnotouch
        simp only [Bool.or_eq_false_iff] at hnotouch
        exact map_evalConcOperand_eq heq ins.operands hnotouch.1.1
    · simp only [↓reduceIte]
      congr 1
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmem
      unfold instrHasSecretAddr at haddr
      rw [hmem.1.1, hmem.1.2] at haddr
      simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte] at haddr
      have hfm : ∀ ops : List Operand,
          ops.any (memOpHasSecretAddr isa abs) = false →
          ops.filterMap (fun op => match op with | .mem b idx disp sc => some (evalConcMemAddr isa s1 b idx disp sc) | _ => none) =
          ops.filterMap (fun op => match op with | .mem b idx disp sc => some (evalConcMemAddr isa s2 b idx disp sc) | _ => none) := by
        intro ops
        induction ops with
        | nil => intro _; rfl
        | cons hd tl ih =>
          intro h
          simp only [List.any_cons, Bool.or_eq_false_iff] at h
          cases hd with
          | mem b idx disp sc =>
            simp only [memOpHasSecretAddr, Bool.or_eq_false_iff] at h
            have hi : ∀ ir : String, idx = some ir → (abs.getReg isa ir).isSecret = false := by
              intro ir hir
              have h2 := h.1.2
              rw [hir] at h2
              exact h2
            have ha := evalConcMemAddr_eq heq b idx disp sc h.1.1 hi
            simp only [List.filterMap_cons, ha, ih h.2]
          | reg _ | imm _ | label _ _ =>
            simp only [List.filterMap_cons, ih h.2]
      exact hfm ins.operands haddr
  · simp only [↓reduceIte]
    congr 1
    unfold instrHasSecretBranch at hbr
    rw [hcb] at hbr
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
    unfold evalConcBranchCond
    dsimp only at hbr ⊢
    cases hregb : (isa == .arm64 && decide (normMnem ins.mnemonic ∈ ["cbz", "cbnz", "tbz", "tbnz"]))
    · rw [hregb] at hbr
      simp only [Bool.false_eq_true, ↓reduceIte] at hbr ⊢
      exact heq.2.1 hbr
    · rw [hregb] at hbr
      simp only [↓reduceIte] at hbr ⊢
      cases hops : ins.operands with
      | nil => rfl
      | cons hd tl =>
        cases hd with
        | reg r =>
          rw [hops] at hbr
          exact congrArg (· == 0) (heq.1 (isa.normalizeReg r) hbr)
        | imm _ | mem _ _ _ _ | label _ _ => rfl

private theorem stepConcState_preserves_lowEquiv {isa : Isa} {abs : AbsState} {ins : Instr} {s1 s2 : ConcState}
    (heq : LowEquiv isa abs s1 s2) :
    LowEquiv isa (stepAbs isa ins abs) (stepConcState isa abs ins s1) (stepConcState isa abs ins s2) := by
  unfold stepAbs stepAbsWithMetrics stepConcState
  dsimp only
  cases hnoop : (isNopMnem (normMnem ins.mnemonic) || isBranchOp isa (normMnem ins.mnemonic) || isRetOp isa (normMnem ins.mnemonic))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hcall : isCallOp isa (normMnem ins.mnemonic)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases isa with
      | arm64  => exact stepArm64_preserves_lowEquiv heq (normMnem ins.mnemonic) ins.operands
      | x86_64 => exact stepX86_preserves_lowEquiv heq (normMnem ins.mnemonic) ins.operands
    · simp only [↓reduceIte]
      let retReg := match isa with | .x86_64 => "rax" | .arm64 => "x0"
      exact lowEquiv_setFlags (lowEquiv_writeRegRaw heq retReg .pub 0 0 (fun _ => rfl)) false false false (fun _ => rfl)
  · simp only [↓reduceIte]
    exact heq

/-! ### Main Proved Soundness Theorems -/

private theorem fst_pair {α β : Type} (a : α) (b : β) : (a, b).1 = a := rfl
private theorem snd_pair {α β : Type} (a : α) (b : β) : (a, b).2 = b := rfl

private theorem stepConc_eq (isa : Isa) (abs : AbsState) (ins : Instr) (s : ConcState) :
    stepConc isa abs ins s = (stepConcState isa abs ins s, obsOfInstr isa abs ins s) := rfl

private theorem stepConc_fst (isa : Isa) (abs : AbsState) (ins : Instr) (s : ConcState) :
    (stepConc isa abs ins s).1 = stepConcState isa abs ins s :=
  (congrArg Prod.fst (stepConc_eq isa abs ins s)).trans (fst_pair _ _)

private theorem stepConc_snd (isa : Isa) (abs : AbsState) (ins : Instr) (s : ConcState) :
    (stepConc isa abs ins s).2 = obsOfInstr isa abs ins s :=
  (congrArg Prod.snd (stepConc_eq isa abs ins s)).trans (snd_pair _ _)

/-- **Single-Step Non-Interference:** Any instruction passing `stepCheckSafe` emits identical
    microarchitectural events (branches, memory addresses, non-DOIT timings) on low-equivalent
    states and preserves `LowEquiv` under `stepAbs`. -/
theorem step_noninterference (isa : Isa) (abs : AbsState) (ins : Instr) (s1 s2 : ConcState)
    (hsafe : stepCheckSafe isa ins abs = true)
    (heq : LowEquiv isa abs s1 s2) :
    (stepConc isa abs ins s1).2 = (stepConc isa abs ins s2).2 ∧
    LowEquiv isa (stepAbs isa ins abs) (stepConc isa abs ins s1).1 (stepConc isa abs ins s2).1 := by
  rw [stepConc_snd, stepConc_snd, stepConc_fst, stepConc_fst]
  exact ⟨obsOfInstr_eq hsafe heq, stepConcState_preserves_lowEquiv heq⟩

/-- **Stack Residue Independence:** When `abs.stackSecret` is empty (zero unwiped secret stack
    slots at return), low-equivalent states have identical concrete stack memory across all offsets. -/
theorem ret_residue_independent (isa : Isa) (abs : AbsState) (s1 s2 : ConcState)
    (hclean : abs.stackSecret.isEmpty = true)
    (heq : LowEquiv isa abs s1 s2) :
    ∀ off : Int, s1.stack off = s2.stack off := by
  intro off
  apply heq.2.2.1 off
  unfold AbsState.isStackSecret
  cases h : abs.stackSecret with
  | nil => rfl
  | cons _ _ => simp [h] at hclean

/-- **Whole-Trace Non-Interference & Residue Soundness:**
    Any instruction trace passing `auditTraceClean` produces:
    1. Identical observable traces of conditional branches, memory addresses, and non-DOIT timings;
    2. Secret-independent concrete stack residue across every stack offset at function exit. -/
theorem audit_clean_noninterference (isa : Isa) (prog : List Instr) (abs : AbsState)
    (s1 s2 : ConcState)
    (hclean : auditTraceClean isa abs prog = true)
    (heq : LowEquiv isa abs s1 s2) :
    (execTrace isa abs prog s1).2 = (execTrace isa abs prog s2).2 ∧
    (∀ off : Int, (execTrace isa abs prog s1).1.stack off = (execTrace isa abs prog s2).1.stack off) := by
  induction prog generalizing abs s1 s2 with
  | nil =>
    exact ⟨rfl, ret_residue_independent isa abs s1 s2 hclean heq⟩
  | cons ins rest ih =>
    unfold auditTraceClean at hclean
    simp only [Bool.and_eq_true] at hclean
    have hstep := step_noninterference isa abs ins s1 s2 hclean.1 heq
    have hrest := ih (stepAbs isa ins abs) (stepConc isa abs ins s1).1 (stepConc isa abs ins s2).1 hclean.2 hstep.2
    unfold execTrace
    cases h1 : stepConc isa abs ins s1 with
    | mk s1' ev1 =>
      cases h2 : stepConc isa abs ins s2 with
      | mk s2' ev2 =>
        rw [h1, h2] at hstep hrest
        cases hr1 : execTrace isa (stepAbs isa ins abs) rest s1' with
        | mk sf1 evs1 =>
          cases hr2 : execTrace isa (stepAbs isa ins abs) rest s2' with
          | mk sf2 evs2 =>
            rw [hr1, hr2] at hrest
            simp only [hr1, hr2] at hstep hrest ⊢
            rw [hstep.1, hrest.1]
            exact ⟨rfl, hrest.2⟩

end LeanBinCheck.Audit
