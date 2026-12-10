import LeanBinCheck.Manifest
import LeanBinCheck.Doit
import LeanBinCheck.Audit

/-!
# `lean-bincheck` CLI Entry Point

Commands:
- `lean-bincheck self-test`
- `lean-bincheck audit --manifest <path> --binary <path> [--isa auto|x86_64|arm64] [--json <out>] [--strict]`
-/

open LeanBinCheck.Manifest
open LeanBinCheck.Doit
open LeanBinCheck.Audit

private def padRight (s : String) (w : Nat) : String :=
  if s.length >= w then s
  else s ++ String.ofList (List.replicate (w - s.length) ' ')

private def formatHex (n : Nat) : String :=
  let digits := "0123456789abcdef".toList.toArray
  let rec go : Nat → Nat → List Char → List Char
    | 0, _, acc => acc
    | _, 0, acc => if acc.isEmpty then ['0'] else acc
    | fuel + 1, v, acc =>
      let d := v % 16
      let ch := digits[d]?.getD '0'
      go fuel (v / 16) (ch :: acc)
  "0x" ++ String.ofList (go 20 n [])

private def violationToJson (v : Violation) : JsonVal :=
  .jObj [
    ("kind", .jStr v.kind),
    ("addr", .jStr (formatHex v.addr)),
    ("mnemonic", .jStr v.mnemonic),
    ("detail", .jStr v.detail)
  ]

private def reportToJson (spec : SymbolSpec) (r : AuditReport) : JsonVal :=
  .jObj [
    ("symbol", .jStr r.symbol),
    ("isa", .jStr r.isa.toString),
    ("tier", .jStr r.tier.toString),
    ("clean", .jBool r.isClean),
    ("expectClean", .jBool spec.expectClean),
    ("instrCount", .jInt (Int.ofNat r.instrCount)),
    ("secretBranches", .jInt (Int.ofNat r.secretBranches)),
    ("secretAddrs", .jInt (Int.ofNat r.secretAddrs)),
    ("nonDoitOps", .jArr (r.nonDoitOps.map .jStr)),
    ("secretSpillStores", .jInt (Int.ofNat r.secretSpillStores)),
    ("liveSecretSlotsAtCall", .jInt (Int.ofNat r.liveSecretSlotsAtCall)),
    ("unwipedSecretSlotsAtRet", .jInt (Int.ofNat r.unwipedSecretSlotsAtRet)),
    ("zeroStoresBeforeFree", .jInt (Int.ofNat r.zeroStoresBeforeFree)),
    ("expectWipeBytes", .jInt (Int.ofNat r.expectWipeBytes)),
    ("assertCalls", .jArr (r.assertCalls.map .jStr)),
    ("outlinedCalls", .jArr (r.outlinedCalls.map .jStr)),
    ("findingKinds", .jArr (r.findingKinds.map .jStr)),
    ("violations", .jArr (r.violations.map violationToJson))
  ]

private def summarizeReport (r : AuditReport) : String :=
  if r.isClean then
    if r.expectWipeBytes > 0 then
      s!"ok (wiped {r.zeroStoresBeforeFree}/{r.expectWipeBytes} B)"
    else
      "ok"
  else
    let parts := r.violations.map (fun v => s!"{v.kind}: {v.detail}")
    String.intercalate "; " parts

private def checkExpectation (strict : Bool) (spec : SymbolSpec) (r : AuditReport) : (Bool × String) :=
  if strict then
    if r.isClean then (true, "PASS") else (false, "FAIL")
  else if spec.expectClean then
    if r.isClean then (true, "PASS") else (false, "UNEXPECTED FAIL")
  else
    if r.isClean then
      (false, "FALSE CLEAN (missed mutation!)")
    else
      let kinds := r.findingKinds
      let missing := spec.expectedKinds.filter (fun k => !kinds.contains k)
      if missing.isEmpty then
        (true, "CAUGHT (expected)")
      else
        (false, s!"WRONG DIAGNOSIS (missing: {String.intercalate "," missing})")

/-! ## Built-in `self-test` Suite (x86-64 + ARM64 Positive & Negative Controls) -/

private structure SelfTestCase where
  name          : String
  isa           : Isa
  spec          : SymbolSpec
  disasm        : String
  expectClean   : Bool
  expectedKinds : List String := []

private def selfTestCases : List SelfTestCase := [
  -- ==================== x86-64 POSITIVE CONTROLS ====================
  {
    name := "x86_64/clean_ct_eq"
    isa := .x86_64
    spec := {
      symbol := "bc_ct_eq",
      objShapes := [
        { reg := "rdi", sizeBytes := 32, secretOffsets := [0, 8, 16, 24] },
        { reg := "rsi", sizeBytes := 32, secretOffsets := [0, 8, 16, 24] }
      ]
    }
    disasm :=
      "0000000000001000 <bc_ct_eq>:\n" ++
      "    1000:\t55                   \tpushq  %rbp\n" ++
      "    1001:\t48 89 e5             \tmovq   %rsp,%rbp\n" ++
      "    1004:\t48 8b 06             \tmovq   (%rsi),%rax\n" ++
      "    1007:\t48 33 07             \txorq   (%rdi),%rax\n" ++
      "    100a:\t48 8b 4e 08          \tmovq   0x8(%rsi),%rcx\n" ++
      "    100e:\t48 33 4f 08          \txorq   0x8(%rdi),%rcx\n" ++
      "    1012:\t48 09 c1             \torq    %rax,%rcx\n" ++
      "    1015:\t31 c0                \txorl   %eax,%eax\n" ++
      "    1017:\t48 85 c9             \ttestq  %rcx,%rcx\n" ++
      "    101a:\t0f 94 c0             \tsete   %al\n" ++
      "    101d:\t5d                   \tpopq   %rbp\n" ++
      "    101e:\tc3                   \tretq\n"
    expectClean := true
  },
  {
    name := "x86_64/clean_ct_select"
    isa := .x86_64
    spec := { symbol := "bc_ct_select", secretRegs := ["rdi", "rsi", "rdx"] }
    disasm :=
      "0000000000001040 <bc_ct_select>:\n" ++
      "    1040:\t48 89 f0             \tmovq   %rsi,%rax\n" ++
      "    1043:\t83 e7 01             \tandl   $0x1,%edi\n" ++
      "    1046:\t48 f7 df             \tnegq   %rdi\n" ++
      "    1049:\t48 31 d0             \txorq   %rdx,%rax\n" ++
      "    104c:\t48 21 f8             \tandq   %rdi,%rax\n" ++
      "    104f:\t48 31 d0             \txorq   %rdx,%rax\n" ++
      "    1052:\tc3                   \tretq\n"
    expectClean := true
  },
  {
    name := "x86_64/clean_wipe_explicit"
    isa := .x86_64
    spec := {
      symbol := "bc_wipe_explicit",
      objShapes := [{ reg := "rdi", sizeBytes := 32, secretOffsets := [0, 8, 16, 24] }],
      expectWipeBytes := 32
    }
    disasm :=
      "0000000000001060 <bc_wipe_explicit>:\n" ++
      "    1060:\t48 c7 07 00 00 00 00 \tmovq   $0x0,(%rdi)\n" ++
      "    1067:\t48 c7 47 08 00 00 00 00 \tmovq   $0x0,0x8(%rdi)\n" ++
      "    106f:\t48 c7 47 10 00 00 00 00 \tmovq   $0x0,0x10(%rdi)\n" ++
      "    1077:\t48 c7 47 18 00 00 00 00 \tmovq   $0x0,0x18(%rdi)\n" ++
      "    107f:\te9 00 10 00 00       \tjmp    2084 <free@plt>\n"
    expectClean := true
  },
  -- ==================== x86-64 NEGATIVE CONTROLS ====================
  {
    name := "x86_64/mut_secret_branch"
    isa := .x86_64
    spec := {
      symbol := "bc_mut_branch",
      objShapes := [
        { reg := "rdi", sizeBytes := 32 },
        { reg := "rsi", sizeBytes := 32 }
      ]
    }
    disasm :=
      "0000000000001100 <bc_mut_branch>:\n" ++
      "    1100:\t48 8b 07             \tmovq   (%rdi),%rax\n" ++
      "    1103:\t48 39 06             \tcmpq   %rax,(%rsi)\n" ++
      "    1106:\t75 06                \tjne    110e <bc_mut_branch+0xe>\n" ++
      "    1108:\tb8 01 00 00 00       \tmovl   $0x1,%eax\n" ++
      "    110d:\tc3                   \tretq\n" ++
      "    110e:\t31 c0                \txorl   %eax,%eax\n" ++
      "    1110:\tc3                   \tretq\n"
    expectClean := false
    expectedKinds := ["secret-branch"]
  },
  {
    name := "x86_64/mut_secret_table_addr"
    isa := .x86_64
    spec := { symbol := "bc_mut_table", secretRegs := ["rdi"] }
    disasm :=
      "0000000000001120 <bc_mut_table>:\n" ++
      "    1120:\t40 0f b6 c7          \tmovzbl %dil,%eax\n" ++
      "    1124:\t48 8d 0d 10 01 00 00 \tleaq   0x110(%rip),%rcx # 123b <bc_sbox>\n" ++
      "    112b:\t0f b6 04 08          \tmovzbl (%rax,%rcx),%eax\n" ++
      "    112f:\tc3                   \tretq\n"
    expectClean := false
    expectedKinds := ["secret-addr"]
  },
  {
    name := "x86_64/mut_non_doit_div"
    isa := .x86_64
    spec := { symbol := "bc_mut_div", secretRegs := ["rdi", "rsi"] }
    disasm :=
      "0000000000001140 <bc_mut_div>:\n" ++
      "    1140:\t48 89 f8             \tmovq   %rdi,%rax\n" ++
      "    1143:\t31 d2                \txorl   %edx,%edx\n" ++
      "    1145:\t48 83 ce 01          \torq    $0x1,%rsi\n" ++
      "    1149:\t48 f7 f6             \tdivq   %rsi\n" ++
      "    114c:\tc3                   \tretq\n"
    expectClean := false
    expectedKinds := ["non-doit"]
  },
  {
    name := "x86_64/mut_non_doit_lock"
    isa := .x86_64
    spec := { symbol := "bc_mut_lock", objShapes := [{ reg := "rdi", sizeBytes := 8 }] }
    disasm :=
      "0000000000001160 <bc_mut_lock>:\n" ++
      "    1160:\tf0 48 83 07 01       \tlock addq $0x1,(%rdi)\n" ++
      "    1165:\tc3                   \tretq\n"
    expectClean := false
    expectedKinds := ["non-doit"]
  },
  {
    name := "x86_64/mut_non_doit_simd"
    isa := .x86_64
    spec := { symbol := "bc_mut_simd", secretRegs := ["xmm0", "xmm1"] }
    disasm :=
      "0000000000001170 <bc_mut_simd>:\n" ++
      "    1170:\t66 0f ef c1          \tpxor   %xmm1,%xmm0\n" ++
      "    1174:\tc3                   \tretq\n"
    expectClean := false
    expectedKinds := ["non-doit"]
  },
  {
    name := "x86_64/mut_dse_wipe"
    isa := .x86_64
    spec := {
      symbol := "bc_mut_dse_wipe",
      objShapes := [{ reg := "rdi", sizeBytes := 32 }],
      expectWipeBytes := 32
    }
    disasm :=
      "0000000000001180 <bc_mut_dse_wipe>:\n" ++
      "    1180:\te9 00 10 00 00       \tjmp    2185 <free@plt>\n"
    expectClean := false
    expectedKinds := ["missing-wipe"]
  },
  {
    name := "x86_64/mut_unwiped_spill"
    isa := .x86_64
    spec := { symbol := "bc_mut_spill", secretRegs := ["rdi", "rsi"] }
    disasm :=
      "0000000000001190 <bc_mut_spill>:\n" ++
      "    1190:\t55                   \tpushq  %rbp\n" ++
      "    1191:\t48 89 e5             \tmovq   %rsp,%rbp\n" ++
      "    1194:\t48 83 ec 20          \tsubq   $0x20,%rsp\n" ++
      "    1198:\t48 89 7d f8          \tmovq   %rdi,-0x8(%rbp)\n" ++
      "    119c:\t48 89 75 f0          \tmovq   %rsi,-0x10(%rbp)\n" ++
      "    11a0:\te8 5b 00 00 00       \tcallq  1200 <bc_spill_sink>\n" ++
      "    11a5:\t48 8b 45 f8          \tmovq   -0x8(%rbp),%rax\n" ++
      "    11a9:\t48 33 45 f0          \txorq   -0x10(%rbp),%rax\n" ++
      "    11ad:\t48 83 c4 20          \taddq   $0x20,%rsp\n" ++
      "    11b1:\t5d                   \tpopq   %rbp\n" ++
      "    11b2:\tc3                   \tretq\n"
    expectClean := false
    expectedKinds := ["unwiped-stack-spill"]
  },
  {
    name := "x86_64/mut_assert_and_outlined"
    isa := .x86_64
    spec := { symbol := "bc_mut_assert", secretRegs := ["rdi"] }
    disasm :=
      "00000000000011c0 <bc_mut_assert>:\n" ++
      "    11c0:\te8 3b 01 00 00       \tcallq  1300 <__assert_fail@plt>\n" ++
      "    11c5:\te8 46 01 00 00       \tcallq  1310 <OUTLINED_FUNCTION_0>\n" ++
      "    11ca:\tc3                   \tretq\n"
    expectClean := false
    expectedKinds := ["assert-call", "outlined-call"]
  },
  -- ==================== ARM64 POSITIVE CONTROLS ====================
  {
    name := "arm64/clean_ct_eq"
    isa := .arm64
    spec := {
      symbol := "bc_ct_eq",
      objShapes := [
        { reg := "x0", sizeBytes := 32, secretOffsets := [0, 8, 16, 24] },
        { reg := "x1", sizeBytes := 32, secretOffsets := [0, 8, 16, 24] }
      ]
    }
    disasm :=
      "0000000100000460 <_bc_ct_eq>:\n" ++
      "100000460: f9400008    \tldr\tx8, [x0]\n" ++
      "100000464: a9402829    \tldp\tx9, x10, [x1]\n" ++
      "100000468: ca080128    \teor\tx8, x9, x8\n" ++
      "10000046c: f9400409    \tldr\tx9, [x0, #0x8]\n" ++
      "100000470: ca090149    \teor\tx9, x10, x9\n" ++
      "100000474: aa080128    \torr\tx8, x9, x8\n" ++
      "100000478: f100011f    \tcmp\tx8, #0x0\n" ++
      "10000047c: 1a9f07e8    \tcset\tw8, ne\n" ++
      "100000480: d2400100    \teor\tx0, x8, #0x1\n" ++
      "100000484: d65f03c0    \tret\n"
    expectClean := true
  },
  {
    name := "arm64/clean_ct_select"
    isa := .arm64
    spec := { symbol := "bc_ct_select", secretRegs := ["x0", "x1", "x2"] }
    disasm :=
      "00000001000004a4 <_bc_ct_select>:\n" ++
      "1000004a4: 93400008    \tsbfx\tx8, x0, #0, #1\n" ++
      "1000004a8: 8a010109    \tand\tx9, x8, x1\n" ++
      "1000004ac: 8a280048    \tbic\tx8, x2, x8\n" ++
      "1000004b0: aa080120    \torr\tx0, x9, x8\n" ++
      "1000004b4: d65f03c0    \tret\n"
    expectClean := true
  },
  {
    name := "arm64/clean_wipe_explicit"
    isa := .arm64
    spec := {
      symbol := "bc_wipe_explicit",
      objShapes := [{ reg := "x0", sizeBytes := 32, secretOffsets := [0, 8, 16, 24] }],
      expectWipeBytes := 32
    }
    disasm :=
      "00000001000004b8 <_bc_wipe_explicit>:\n" ++
      "1000004b8: f900001f    \tstr\txzr, [x0]\n" ++
      "1000004bc: f900041f    \tstr\txzr, [x0, #0x8]\n" ++
      "1000004c0: f900081f    \tstr\txzr, [x0, #0x10]\n" ++
      "1000004c4: f9000c1f    \tstr\txzr, [x0, #0x18]\n" ++
      "1000004c8: 14000070    \tb\t0x100000688 <_free>\n"
    expectClean := true
  },
  -- ==================== ARM64 NEGATIVE CONTROLS ====================
  {
    name := "arm64/mut_secret_branch"
    isa := .arm64
    spec := {
      symbol := "bc_mut_branch",
      objShapes := [{ reg := "x0", sizeBytes := 32 }, { reg := "x1", sizeBytes := 32 }]
    }
    disasm :=
      "00000001000004cc <_bc_mut_branch>:\n" ++
      "1000004cc: f9400008    \tldr\tx8, [x0]\n" ++
      "1000004d0: f9400029    \tldr\tx9, [x1]\n" ++
      "1000004d4: eb09011f    \tcmp\tx8, x9\n" ++
      "1000004d8: 54000061    \tb.ne\t0x1000004e4 <_bc_mut_branch+0x18>\n" ++
      "1000004dc: d2800020    \tmov\tx0, #0x1\n" ++
      "1000004e0: d65f03c0    \tret\n" ++
      "1000004e4: d2800000    \tmov\tx0, #0x0 ; =0\n" ++
      "1000004e8: d65f03c0    \tret\n"
    expectClean := false
    expectedKinds := ["secret-branch"]
  },
  {
    name := "arm64/mut_secret_table_addr"
    isa := .arm64
    spec := { symbol := "bc_mut_table", secretRegs := ["x0"] }
    disasm :=
      "0000000100000518 <_bc_mut_table>:\n" ++
      "100000518: 92401c08    \tand\tx8, x0, #0xff\n" ++
      "10000051c: 90000009    \tadrp\tx9, 0x100000000\n" ++
      "100000520: 911a8129    \tadd\tx9, x9, #0x6a0\n" ++
      "100000524: 38686920    \tldrb\tw0, [x9, x8]\n" ++
      "100000528: d65f03c0    \tret\n"
    expectClean := false
    expectedKinds := ["secret-addr"]
  },
  {
    name := "arm64/mut_non_dit_udiv"
    isa := .arm64
    spec := { symbol := "bc_mut_div", secretRegs := ["x0", "x1"] }
    disasm :=
      "000000010000052c <_bc_mut_div>:\n" ++
      "10000052c: b2400028    \torr\tx8, x1, #0x1\n" ++
      "100000530: 9ac80800    \tudiv\tx0, x0, x8\n" ++
      "100000534: d65f03c0    \tret\n"
    expectClean := false
    expectedKinds := ["non-doit"]
  },
  {
    name := "arm64/mut_non_dit_atomic"
    isa := .arm64
    spec := { symbol := "bc_mut_atomic", objShapes := [{ reg := "x0", sizeBytes := 8 }] }
    disasm :=
      "0000000100000538 <_bc_mut_atomic>:\n" ++
      "100000538: c85f7c08    \tldxr\tx8, [x0]\n" ++
      "10000053c: d65f03c0    \tret\n"
    expectClean := false
    expectedKinds := ["non-doit"]
  },
  {
    name := "arm64/mut_non_dit_neon"
    isa := .arm64
    spec := { symbol := "bc_mut_neon", secretRegs := ["v0", "v1"] }
    disasm :=
      "0000000100000540 <_bc_mut_neon>:\n" ++
      "100000540: 6e211c00    \teor.16b\tv0, v0, v1\n" ++
      "100000544: d65f03c0    \tret\n"
    expectClean := false
    expectedKinds := ["non-doit"]
  },
  {
    name := "arm64/mut_dse_wipe"
    isa := .arm64
    spec := {
      symbol := "bc_mut_dse_wipe",
      objShapes := [{ reg := "x0", sizeBytes := 32 }],
      expectWipeBytes := 32
    }
    disasm :=
      "0000000100000548 <_bc_mut_dse_wipe>:\n" ++
      "100000548: 14000054    \tb\t0x100000698 <_free>\n"
    expectClean := false
    expectedKinds := ["missing-wipe"]
  },
  {
    name := "arm64/mut_unwiped_spill"
    isa := .arm64
    spec := { symbol := "bc_mut_spill", secretRegs := ["x0", "x1", "x2", "x3"] }
    disasm :=
      "0000000100000550 <_bc_mut_spill>:\n" ++
      "100000550: d100c3ff    \tsub\tsp, sp, #0x30\n" ++
      "100000554: a9027bfd    \tstp\tx29, x30, [sp, #0x20]\n" ++
      "100000558: 910083fd    \tadd\tx29, sp, #0x20\n" ++
      "10000055c: f81f83a0    \tstur\tx0, [x29, #-0x8]\n" ++
      "100000560: f9000be1    \tstr\tx1, [sp, #0x10]\n" ++
      "100000564: 97fffff7    \tbl\t0x10000053c <_bc_spill_sink>\n" ++
      "100000568: f85f83a8    \tldur\tx8, [x29, #-0x8]\n" ++
      "10000056c: a9427bfd    \tldp\tx29, x30, [sp, #0x20]\n" ++
      "100000570: 9100c3ff    \tadd\tsp, sp, #0x30\n" ++
      "100000574: d65f03c0    \tret\n"
    expectClean := false
    expectedKinds := ["unwiped-stack-spill"]
  },
  {
    name := "arm64/mut_assert_and_outlined"
    isa := .arm64
    spec := { symbol := "bc_mut_assert", secretRegs := ["x0"] }
    disasm :=
      "0000000100000580 <_bc_mut_assert>:\n" ++
      "100000580: 97ffff00    \tbl\t0x100000180 <___assert_rtn>\n" ++
      "100000584: 97ffff01    \tbl\t0x100000188 <_OUTLINED_FUNCTION_0>\n" ++
      "100000588: d65f03c0    \tret\n"
    expectClean := false
    expectedKinds := ["assert-call", "outlined-call"]
  }
]

private def runSelfTest : IO UInt32 := do
  IO.println "lean-bincheck self-test (x86-64 DOIT + ARM64 DIT + residue + manifest round-trip)"
  IO.println "--------------------------------------------------------------------------------"
  let mut passed : Nat := 0
  let mut failed : Nat := 0
  -- 1. Manifest JSON round-trip test
  let sampleManifest : SecretManifest := {
    isa := .arm64
    symbols := [
      {
        symbol := "bc_wipe_explicit",
        secretRegs := ["arg0"],
        pubRegs := ["arg1"],
        objShapes := [{ reg := "arg0", sizeBytes := 32, secretOffsets := [0, 8, 16, 24] }],
        expectWipeBytes := 32,
        tier := .fast,
        expectClean := true
      }
    ]
  }
  match parseManifest sampleManifest.renderJson with
  | .ok parsed =>
    if parsed == sampleManifest then
      IO.println s!"  [PASS] {padRight "manifest/json_roundtrip" 34} CLEAN"
      passed := passed + 1
    else
      IO.println s!"  [FAIL] {padRight "manifest/json_roundtrip" 34} round-trip mismatch"
      failed := failed + 1
  | .error e =>
    IO.println s!"  [FAIL] {padRight "manifest/json_roundtrip" 34} parse error: {e}"
    failed := failed + 1

  -- 2. Static ISA positive & negative controls
  for tc in selfTestCases do
    let fns := parseObjdump tc.isa tc.disasm
    match findSymbolFn fns tc.spec.symbol with
    | none =>
      IO.println s!"  [FAIL] {padRight tc.name 34} symbol `{tc.spec.symbol}` not parsed"
      failed := failed + 1
    | some fn =>
      let spec' := { tc.spec with expectClean := tc.expectClean, expectedKinds := tc.expectedKinds }
      let rep := auditFn tc.isa spec' fn
      let (ok, status) := checkExpectation false spec' rep
      let verdict := if rep.isClean then "CLEAN" else "FAIL "
      if ok then
        IO.println s!"  [PASS] {padRight tc.name 34} {verdict} ({status}) — {summarizeReport rep}"
        passed := passed + 1
      else
        IO.println s!"  [FAIL] {padRight tc.name 34} {verdict} ({status}) — {summarizeReport rep}"
        failed := failed + 1

  IO.println "--------------------------------------------------------------------------------"
  IO.println s!"Summary: {passed} passed, {failed} failed (total {passed + failed})"
  return if failed == 0 then 0 else 1

/-! ## Real Binary `audit` Subcommand -/

private structure AuditCliOpts where
  manifestPath : Option String := none
  binaryPath   : Option String := none
  isaOverride  : Option Isa := none
  jsonOut      : Option String := none
  strict       : Bool := false

private def parseAuditArgs : List String → Except String AuditCliOpts
  | args => go args {}
where
  go : List String → AuditCliOpts → Except String AuditCliOpts
    | [], opts => .ok opts
    | "--manifest" :: p :: rest, opts => go rest { opts with manifestPath := some p }
    | "--binary" :: p :: rest, opts => go rest { opts with binaryPath := some p }
    | "--json" :: p :: rest, opts => go rest { opts with jsonOut := some p }
    | "--strict" :: rest, opts => go rest { opts with strict := true }
    | "--isa" :: v :: rest, opts =>
      if v.toLower == "auto" then go rest { opts with isaOverride := none }
      else
        match Isa.ofString? v with
        | some isa => go rest { opts with isaOverride := some isa }
        | none     => .error s!"invalid --isa value '{v}' (expected auto|x86_64|arm64)"
    | flag :: _, _ => .error s!"unknown or incomplete argument '{flag}'"

private def runObjdump (binaryPath : String) : IO (Except String String) := do
  let tryCmd (cmd : String) (args : Array String) : IO (Option (UInt32 × String × String)) := do
    try
      let out ← IO.Process.output { cmd, args }
      return some (out.exitCode, out.stdout, out.stderr)
    catch _ =>
      return none
  match ← tryCmd "objdump" #["-d", binaryPath] with
  | some (0, stdout, _) => return .ok stdout
  | some (code, _, stderr) =>
    match ← tryCmd "llvm-objdump" #["-d", binaryPath] with
    | some (0, stdout, _) => return .ok stdout
    | _ => return .error s!"objdump -d failed (exit {code}): {stderr}"
  | none =>
    match ← tryCmd "llvm-objdump" #["-d", binaryPath] with
    | some (0, stdout, _) => return .ok stdout
    | some (code, _, stderr) => return .error s!"llvm-objdump -d failed (exit {code}): {stderr}"
    | none => return .error "neither `objdump` nor `llvm-objdump` was found on PATH"

private def runAudit (args : List String) : IO UInt32 := do
  let opts ← match parseAuditArgs args with
    | .ok o    => pure o
    | .error e =>
      IO.eprintln s!"error: {e}"
      return 1
  let some manifestPath := opts.manifestPath
    | IO.eprintln "error: missing required --manifest <path>"
      return 1
  let some binaryPath := opts.binaryPath
    | IO.eprintln "error: missing required --binary <path>"
      return 1
  let manifestText ← IO.FS.readFile manifestPath
  let disasmText ← match ← runObjdump binaryPath with
    | .ok txt  => pure txt
    | .error e =>
      IO.eprintln s!"error: {e}"
      return 1
  let detectedIsa := detectIsaFromObjdump disasmText
  let manifest ← match parseManifest manifestText (detectedIsa.getD .arm64) with
    | .ok m    => pure m
    | .error e =>
      IO.eprintln s!"error: failed to parse manifest '{manifestPath}': {e}"
      return 1
  let isa := opts.isaOverride.getD (detectedIsa.getD manifest.isa)
  let fns := parseObjdump isa disasmText

  IO.println s!"lean-bincheck audit | isa={isa} | binary={binaryPath} | manifest={manifestPath}"
  IO.println "------------------------------------------------------------------------------------------------------------"
  IO.println s!"{padRight "SYMBOL" 22} {padRight "TIER" 11} {padRight "INSN" 6} {padRight "VERDICT" 8} {padRight "STATUS" 18} DETAILS"
  IO.println "------------------------------------------------------------------------------------------------------------"

  let mut anyFailure := false
  let mut cleanCount : Nat := 0
  let mut failCount : Nat := 0
  let mut jsonReports : List JsonVal := []

  for spec in manifest.symbols do
    let rep : AuditReport :=
      match findSymbolFn fns spec.symbol with
      | some fn => auditFn isa spec fn
      | none => {
          symbol := spec.symbol, isa, tier := spec.tier, instrCount := 0,
          secretBranches := 0, secretAddrs := 0, nonDoitOps := [],
          secretSpillStores := 0, liveSecretSlotsAtCall := 0, unwipedSecretSlotsAtRet := 0,
          zeroStoresBeforeFree := 0, expectWipeBytes := spec.expectWipeBytes,
          assertCalls := [], outlinedCalls := [],
          violations := [{
            kind := "symbol-not-found", addr := 0, mnemonic := "",
            detail := s!"symbol `{spec.symbol}` not found in disassembly"
          }]
        }
    if rep.isClean then cleanCount := cleanCount + 1 else failCount := failCount + 1
    let (ok, status) := checkExpectation opts.strict spec rep
    if !ok then anyFailure := true
    let verdict := if rep.isClean then "CLEAN" else "FAIL"
    IO.println s!"{padRight spec.symbol 22} {padRight spec.tier.toString 11} {padRight (toString rep.instrCount) 6} {padRight verdict 8} {padRight status 18} {summarizeReport rep}"
    jsonReports := jsonReports ++ [reportToJson spec rep]

  IO.println "------------------------------------------------------------------------------------------------------------"
  IO.println s!"Audited {manifest.symbols.length} symbol(s): {cleanCount} CLEAN, {failCount} FAIL | overall: {if anyFailure then "FAILED" else "PASSED"}"

  if let some outPath := opts.jsonOut then
    let doc : JsonVal := .jObj [
      ("isa", .jStr isa.toString),
      ("binary", .jStr binaryPath),
      ("manifest", .jStr manifestPath),
      ("passed", .jBool (!anyFailure)),
      ("results", .jArr jsonReports)
    ]
    IO.FS.writeFile outPath (doc.render ++ "\n")

  return if anyFailure then 1 else 0

private def usage : String :=
  "Usage:\n" ++
  "  lean-bincheck self-test\n" ++
  "  lean-bincheck audit --manifest <path> --binary <path> [--isa auto|x86_64|arm64] [--json <out>] [--strict]\n"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["self-test"] => runSelfTest
  | "audit" :: rest => runAudit rest
  | ["-h"] | ["--help"] | ["help"] =>
    IO.println usage
    return 0
  | _ =>
    IO.eprintln usage
    return 1
