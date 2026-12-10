import LeanBinCheck.Manifest

/-!
# Intel DOIT (x86-64) & ARMv8.4 DIT (ARM64) Opcode Allowlists

Audited opcode allowlists and hazard classifiers for constant-time binary auditing:
- Intel x86-64 Data Operand Independent Timing (DOIT) allowlist (`isDoitSafeX86`)
- ARMv8.4-A FEAT_DIT Data Independent Timing allowlist (`isDitSafeArm64`)
- Explicit classifiers for division, SIMD/NEON/FP, atomics/`lock`, branches, calls, returns,
  and explicit zero-stores.
- Kernel-checked classification theorems proving that division, atomics/`lock`, and SIMD/NEON
  opcodes are unconditionally rejected by both allowlists.
-/

namespace LeanBinCheck.Doit

open LeanBinCheck.Manifest

private def asciiLowerChar (c : Char) : Char :=
  if 'A'.toNat ≤ c.toNat && c.toNat ≤ 'Z'.toNat then Char.ofNat (c.toNat + 32) else c

private def dropLeadingWs : List Char → List Char
  | ' ' :: r | '\t' :: r | '\n' :: r | '\r' :: r => dropLeadingWs r
  | r => r

/-- Pure kernel-reducible mnemonic normalizer: trims ASCII whitespace and lowercases ASCII. -/
def normMnem (m : String) : String :=
  let trimmed := (dropLeadingWs (dropLeadingWs m.toList).reverse).reverse
  String.ofList (trimmed.map asciiLowerChar)

private def listStartsWith : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | c :: cs, p :: ps => (c == p) && listStartsWith cs ps

/-- Pure kernel-reducible prefix check on strings. -/
def strStartsWith (s pref : String) : Bool :=
  listStartsWith s.toList pref.toList

/-- Check whether `s` starts with any prefix in `prefs`. -/
def startsWithAny (s : String) (prefs : List String) : Bool :=
  prefs.any (fun p => strStartsWith s p)

/-- Check whether `s` contains character `c`. -/
def containsChar (s : String) (c : Char) : Bool :=
  s.toList.any (· == c)

/-- True if `reg` is a SIMD, FP, or vector register on `isa`. -/
def isSimdReg (isa : Isa) (reg : String) : Bool :=
  let r0 := normMnem reg
  let r := match r0.toList with
    | '%' :: rest => String.ofList rest
    | _           => r0
  match isa with
  | .x86_64 =>
    startsWithAny r ["xmm", "ymm", "zmm", "mm", "st(", "k0", "k1", "k2", "k3", "k4", "k5", "k6", "k7"]
  | .arm64 =>
    match r.toList with
    | h :: d :: _ =>
      (h == 'v' || h == 'q' || h == 'd' || h == 's' || h == 'h' || h == 'b' || h == 'z') &&
      d.isDigit
    | _ => false

/-- Classify variable-latency integer and floating-point division instructions. -/
def isDivOp (isa : Isa) (mnem : String) : Bool :=
  let m := normMnem mnem
  match isa with
  | .x86_64 =>
    m ∈ [
      "div", "divb", "divw", "divl", "divq",
      "idiv", "idivb", "idivw", "idivl", "idivq",
      "divss", "divsd", "divps", "divpd",
      "vdivss", "vdivsd", "vdivps", "vdivpd",
      "fdiv", "fdivp", "fdivr", "fdivrp", "fidiv", "fidivr"
    ]
  | .arm64 =>
    m ∈ ["udiv", "sdiv", "fdiv"] || strStartsWith m "fdiv."

/-- Classify atomic, `lock`-prefixed, and load-exclusive/store-exclusive instructions. -/
def isAtomicOp (isa : Isa) (mnem : String) : Bool :=
  let m := normMnem mnem
  match isa with
  | .x86_64 =>
    m == "lock" || strStartsWith m "lock " ||
    startsWithAny m ["xchg", "cmpxchg", "xadd"]
  | .arm64 =>
    startsWithAny m [
      "ldxr", "ldaxr", "stxr", "stlxr",
      "ldxp", "ldaxp", "stxp", "stlxp",
      "cas", "swp",
      "ldadd", "ldclr", "ldeor", "ldset",
      "ldsmax", "ldsmin", "ldumax", "ldumin",
      "stadd", "stclr", "steor", "stset"
    ]

/-- Classify SSE/AVX/x87 (x86-64) and NEON/AdvSIMD/FP/SVE (ARM64) instructions. -/
def isSimdOp (isa : Isa) (mnem : String) : Bool :=
  let m := normMnem mnem
  match isa with
  | .x86_64 =>
    strStartsWith m "v" ||
    (strStartsWith m "p" && !strStartsWith m "push" && !strStartsWith m "pop") ||
    startsWithAny m [
      "movaps", "movups", "movapd", "movupd", "movdqa", "movdqu",
      "movss", "movsd", "movd", "movhps", "movlps", "movhlps", "movlhps",
      "addps", "addpd", "addss", "addsd",
      "subps", "subpd", "subss", "subsd",
      "mulps", "mulpd", "mulss", "mulsd",
      "divps", "divpd", "divss", "divsd",
      "xorps", "xorpd", "andps", "andpd", "andnps", "andnpd", "orps", "orpd",
      "sqrt", "rsqrt", "rcp", "shufp", "unpck", "comis", "ucomis", "cvt",
      "aes", "sha", "fadd", "fsub", "fmul", "fdiv", "fld", "fst", "fxch"
    ]
  | .arm64 =>
    -- ARM64 vector arrangement suffixes (e.g. `movi.2d`, `eor.16b`, `add.4s`)
    -- Conditional branches like `b.eq` start with `"b."`, not vector ops.
    (containsChar m '.' && !strStartsWith m "b.") ||
    startsWithAny m [
      "movi", "mvni", "fmov", "fadd", "fsub", "fmul", "fdiv", "fsqrt",
      "fcmp", "fcmpe", "fcsel", "fcvt", "fneg", "fabs", "fmadd", "fmsub",
      "dup", "ins", "umov", "smov", "ld1", "ld2", "ld3", "ld4",
      "st1", "st2", "st3", "st4", "tbl", "tbx", "uzp", "zip", "trn",
      "pmul", "aese", "aesd", "aesmc", "aesimc", "sha"
    ]

/-- Classify conditional branch instructions. -/
def isCondBranchOp (isa : Isa) (mnem : String) : Bool :=
  let m := normMnem mnem
  match isa with
  | .x86_64 =>
    m ∈ [
      "je", "jne", "jz", "jnz", "ja", "jae", "jb", "jbe",
      "jg", "jge", "jl", "jle", "jc", "jnc", "jo", "jno",
      "js", "jns", "jp", "jnp", "jpe", "jpo",
      "jcxz", "jecxz", "jrcxz", "loop", "loope", "loopne"
    ]
  | .arm64 =>
    m ∈ [
      "b.eq", "b.ne", "b.cs", "b.hs", "b.cc", "b.lo",
      "b.mi", "b.pl", "b.vs", "b.vc", "b.hi", "b.ls",
      "b.ge", "b.lt", "b.gt", "b.le",
      "cbz", "cbnz", "tbz", "tbnz"
    ]

/-- Classify unconditional branch/jump instructions. -/
def isUncondBranchOp (isa : Isa) (mnem : String) : Bool :=
  let m := normMnem mnem
  match isa with
  | .x86_64 => m ∈ ["jmp", "jmpq"]
  | .arm64  => m ∈ ["b", "br"]

/-- Classify any branch (conditional or unconditional). -/
def isBranchOp (isa : Isa) (mnem : String) : Bool :=
  isCondBranchOp isa mnem || isUncondBranchOp isa mnem

/-- Classify function call instructions. -/
def isCallOp (isa : Isa) (mnem : String) : Bool :=
  let m := normMnem mnem
  match isa with
  | .x86_64 => m ∈ ["call", "callq"]
  | .arm64  => m ∈ ["bl", "blr"]

/-- Classify function return instructions. -/
def isRetOp (isa : Isa) (mnem : String) : Bool :=
  let m := normMnem mnem
  match isa with
  | .x86_64 => m ∈ ["ret", "retq"]
  | .arm64  => m ∈ ["ret", "retaa", "retab"]

/-- Classify scalar memory store instructions (used for spill and zero-wipe tracking). -/
def isStoreMnem (isa : Isa) (mnem : String) : Bool :=
  let m := normMnem mnem
  match isa with
  | .x86_64 => m ∈ ["mov", "movb", "movw", "movl", "movq"]
  | .arm64  => m ∈ ["str", "strb", "strh", "stur", "sturb", "sturh", "stp"]

/-- Classify explicit scalar zero-store instructions (`srcIsZero = true`). -/
def isZeroStore (isa : Isa) (mnem : String) (srcIsZero : Bool) : Bool :=
  srcIsZero && isStoreMnem isa mnem

/-- Audited Intel x86-64 scalar DOIT (Data Operand Independent Timing) allowlist.
    All variable-latency divisions, atomics/`lock`, and SIMD/FP ops are excluded. -/
def doitX86Allowlist : List String := [
  -- Scalar data movement & sign/zero extension
  "mov", "movb", "movw", "movl", "movq", "movabs", "movabsq",
  "movzx", "movzbl", "movzwl", "movzbq", "movzwq",
  "movsx", "movsbl", "movswl", "movsbq", "movswq", "movsxd", "movslq",
  "lea", "leal", "leaq",
  "push", "pushq", "pop", "popq",
  "bswap", "bswapl", "bswapq",
  "cbw", "cbtw", "cwde", "cwtl", "cdq", "cltd", "cdqe", "cltq", "cqo", "cqto",
  -- Branchless conditional move & setcc (DOIT-safe)
  "cmove", "cmovel", "cmoveq", "cmovne", "cmovnel", "cmovneq",
  "cmovz", "cmovzl", "cmovzq", "cmovnz", "cmovnzl", "cmovnzq",
  "cmova", "cmoval", "cmovaq", "cmovae", "cmovael", "cmovaeq",
  "cmovb", "cmovbl", "cmovbq", "cmovbe", "cmovbel", "cmovbeq",
  "cmovg", "cmovgl", "cmovgq", "cmovge", "cmovgel", "cmovgeq",
  "cmovl", "cmovll", "cmovlq", "cmovle", "cmovlel", "cmovleq",
  "cmovc", "cmovcl", "cmovcq", "cmovnc", "cmovncl", "cmovncq",
  "cmovs", "cmovsl", "cmovsq", "cmovns", "cmovnsl", "cmovnsq",
  "sete", "setne", "setz", "setnz", "seta", "setae", "setb", "setbe",
  "setg", "setge", "setl", "setle", "setc", "setnc", "seto", "setno",
  "sets", "setns", "setp", "setnp",
  -- Scalar integer arithmetic (DOIT-safe)
  "add", "addb", "addw", "addl", "addq",
  "adc", "adcb", "adcw", "adcl", "adcq", "adcx", "adcxl", "adcxq", "adox", "adoxl", "adoxq",
  "sub", "subb", "subw", "subl", "subq",
  "sbb", "sbbb", "sbbw", "sbbl", "sbbq",
  "neg", "negb", "negw", "negl", "negq",
  "inc", "incb", "incw", "incl", "incq",
  "dec", "decb", "decw", "decl", "decq",
  "mul", "mulb", "mulw", "mull", "mulq",
  "imul", "imulb", "imulw", "imull", "imulq",
  "mulx", "mulxl", "mulxq",
  -- Scalar bitwise, shifts, rotates, bit-test (DOIT-safe)
  "and", "andb", "andw", "andl", "andq",
  "or", "orb", "orw", "orl", "orq",
  "xor", "xorb", "xorw", "xorl", "xorq",
  "not", "notb", "notw", "notl", "notq",
  "andn", "andnl", "andnq",
  "shl", "shlb", "shlw", "shll", "shlq",
  "sal", "salb", "salw", "sall", "salq",
  "shr", "shrb", "shrw", "shrl", "shrq",
  "sar", "sarb", "sarw", "sarl", "sarq",
  "shld", "shldw", "shldl", "shldq",
  "shrd", "shrdw", "shrdl", "shrdq",
  "rol", "rolb", "rolw", "roll", "rolq",
  "ror", "rorb", "rorw", "rorl", "rorq",
  "rorx", "rorxl", "rorxq",
  "shlx", "shlxl", "shlxq", "shrx", "shrxl", "shrxq", "sarx", "sarxl", "sarxq",
  "bt", "btl", "btq", "btc", "btcl", "btcq", "btr", "btrl", "btrq", "bts", "btsl", "btsq",
  "bextr", "bextrl", "bextrq", "blsi", "blsil", "blsiq", "blsmsk", "blsr", "bzhi",
  -- Scalar flag-setting comparisons (branching on tainted flags is caught separately)
  "cmp", "cmpb", "cmpw", "cmpl", "cmpq",
  "test", "testb", "testw", "testl", "testq",
  -- Benign control/speculation barriers & nops
  "nop", "nopl", "nopw", "endbr64", "lfence", "mfence", "sfence", "clc", "stc", "cmc"
]

/-- Audited ARMv8.4-A FEAT_DIT scalar Data Independent Timing allowlist.
    Excludes `udiv`/`sdiv`, load/store exclusives and LSE atomics, and NEON/FP vector ops. -/
def ditArm64Allowlist : List String := [
  -- Scalar moves & immediates
  "mov", "movz", "movn", "movk", "mvn",
  -- Scalar integer arithmetic (FEAT_DIT)
  "add", "adds", "adc", "adcs",
  "sub", "subs", "sbc", "sbcs",
  "neg", "negs", "ngc", "ngcs",
  "mul", "madd", "msub", "mneg",
  "umull", "smull", "umulh", "smulh",
  "umaddl", "smaddl", "umsubl", "smsubl",
  -- Scalar bitwise & comparisons
  "and", "ands", "bic", "bics",
  "orr", "orn", "eor", "eon",
  "tst", "cmp", "cmn",
  -- Shifts, rotates, bitfields & extensions
  "lsl", "lsr", "asr", "ror",
  "lslv", "lsrv", "asrv", "rorv",
  "extr", "bfm", "sbfm", "ubfm", "bfxil",
  "sbfx", "ubfx", "sbfiz", "ubfiz", "bfi",
  "sxtb", "sxth", "sxtw", "uxtb", "uxth", "uxtw",
  -- Branchless conditional select & comparison (FEAT_DIT)
  "csel", "csinc", "csinv", "csneg",
  "cset", "csetm", "cinc", "cinv", "cneg",
  "ccmp", "ccmn",
  -- Bit/byte reversal
  "rev", "rev16", "rev32", "rbit",
  -- Scalar loads & stores (address secrecy checked separately)
  "ldr", "ldrb", "ldrh", "ldrsb", "ldrsh", "ldrsw",
  "ldur", "ldurb", "ldurh", "ldursb", "ldursh", "ldursw",
  "ldp", "ldpsw",
  "str", "strb", "strh",
  "stur", "sturb", "sturh",
  "stp",
  -- PC-relative addressing, barriers, PAC/BTI prologue/epilogue & nop
  "adr", "adrp", "nop", "dmb", "dsb", "isb", "bti",
  "pacibsp", "autibsp", "paciasp", "autiasp", "xpaclri", "hint"
]

/-- Intel x86-64 DOIT opcode allowlist predicate. -/
def isDoitSafeX86 (mnem : String) : Bool :=
  !(isDivOp .x86_64 mnem) &&
  !(isAtomicOp .x86_64 mnem) &&
  !(isSimdOp .x86_64 mnem) &&
  (normMnem mnem ∈ doitX86Allowlist)

/-- ARMv8.4 FEAT_DIT opcode allowlist predicate. -/
def isDitSafeArm64 (mnem : String) : Bool :=
  !(isDivOp .arm64 mnem) &&
  !(isAtomicOp .arm64 mnem) &&
  !(isSimdOp .arm64 mnem) &&
  (normMnem mnem ∈ ditArm64Allowlist)

/-- ISA-dispatched timing-safe opcode allowlist check. -/
def isTimingSafeOp (isa : Isa) (mnem : String) : Bool :=
  match isa with
  | .x86_64 => isDoitSafeX86 mnem
  | .arm64  => isDitSafeArm64 mnem

/-! ## Proved Classification Theorems -/

/-- Intel DOIT allowlist unconditionally rejects integer/FP division, `lock`/atomics, and SIMD/AVX. -/
theorem doitX86_rejects_div_lock_simd :
    isDoitSafeX86 "div" = false ∧
    isDoitSafeX86 "divq" = false ∧
    isDoitSafeX86 "idiv" = false ∧
    isDoitSafeX86 "idivq" = false ∧
    isDoitSafeX86 "lock addq" = false ∧
    isDoitSafeX86 "lock xadd" = false ∧
    isDoitSafeX86 "xchg" = false ∧
    isDoitSafeX86 "cmpxchg" = false ∧
    isDoitSafeX86 "pxor" = false ∧
    isDoitSafeX86 "xorps" = false ∧
    isDoitSafeX86 "movups" = false ∧
    isDoitSafeX86 "vpxor" = false := by
  decide

/-- ARMv8.4 DIT allowlist unconditionally rejects `udiv`/`sdiv`, exclusives/LSE atomics, and NEON/FP. -/
theorem ditArm64_rejects_udiv_atomic_neon :
    isDitSafeArm64 "udiv" = false ∧
    isDitSafeArm64 "sdiv" = false ∧
    isDitSafeArm64 "ldxr" = false ∧
    isDitSafeArm64 "stxr" = false ∧
    isDitSafeArm64 "cas" = false ∧
    isDitSafeArm64 "ldadd" = false ∧
    isDitSafeArm64 "movi.2d" = false ∧
    isDitSafeArm64 "eor.16b" = false ∧
    isDitSafeArm64 "fadd" = false ∧
    isDitSafeArm64 "fdiv" = false := by
  decide

/-- Any mnemonic accepted by `isDoitSafeX86` is provably neither division, atomic, nor SIMD. -/
theorem doitX86_implies_not_div_atomic_simd (m : String) (h : isDoitSafeX86 m = true) :
    isDivOp .x86_64 m = false ∧
    isAtomicOp .x86_64 m = false ∧
    isSimdOp .x86_64 m = false := by
  unfold isDoitSafeX86 at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

/-- Any mnemonic accepted by `isDitSafeArm64` is provably neither division, atomic, nor NEON/FP. -/
theorem ditArm64_implies_not_div_atomic_simd (m : String) (h : isDitSafeArm64 m = true) :
    isDivOp .arm64 m = false ∧
    isAtomicOp .arm64 m = false ∧
    isSimdOp .arm64 m = false := by
  unfold isDitSafeArm64 at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

end LeanBinCheck.Doit
