import LeanBinCheck.Manifest
import LeanBinCheck.Doit
import LeanBinCheck.Binary
import LeanBinCheck.Audit

/-!
# `lean-bincheck` CLI Entry Point

Commands:
- `lean-bincheck self-test`
- `lean-bincheck audit --manifest <path> --binary <path> [--isa auto|x86_64|arm64] [--json <out>] [--strict]`
-/

open LeanBinCheck.Manifest
open LeanBinCheck.Doit
open LeanBinCheck.Binary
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
    ("secretShiftCounts", .jInt (Int.ofNat r.secretShiftCounts)),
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
  stubs         : MachOStubTable := {}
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
  },
  -- ==================== FAIL-CLOSED REGRESSIONS (issue #1) ====================
  -- B: a 1-byte public store must not clear an 8-byte secret stack slot.
  {
    name := "x86_64/fc_narrow_store"
    isa := .x86_64
    spec := { symbol := "fc_narrow_store", objShapes := [{ reg := "rdi", sizeBytes := 32 }] }
    disasm :=
      "0000000000002000 <fc_narrow_store>:\n" ++
      "    2000:\t48 83 ec 18          \tsub    $0x18,%rsp\n" ++
      "    2004:\t48 8b 07             \tmov    (%rdi),%rax\n" ++
      "    2007:\t48 89 44 24 08       \tmov    %rax,0x8(%rsp)\n" ++
      "    200c:\tc6 44 24 08 00       \tmovb   $0x0,0x8(%rsp)\n" ++
      "    2011:\t48 8b 44 24 08       \tmov    0x8(%rsp),%rax\n" ++
      "    2016:\t48 c7 44 24 08 00 00 \tmovq   $0x0,0x8(%rsp)\n" ++
      "    201d:\t00 00 \n" ++
      "    201f:\t48 83 c4 18          \tadd    $0x18,%rsp\n" ++
      "    2023:\t48 85 c0             \ttest   %rax,%rax\n" ++
      "    2026:\t74 06                \tje     202e <fc_narrow_store+0x2e>\n" ++
      "    2028:\tb8 01 00 00 00       \tmov    $0x1,%eax\n" ++
      "    202d:\tc3                   \tret\n" ++
      "    202e:\tb8 02 00 00 00       \tmov    $0x2,%eax\n" ++
      "    2033:\tc3                   \tret\n"
    expectClean := false
    expectedKinds := ["secret-branch"]
  },
  -- B: a load that overlaps a secret slot at a different offset is secret.
  {
    name := "x86_64/fc_overlap_load"
    isa := .x86_64
    spec := { symbol := "fc_overlap_load", objShapes := [{ reg := "rdi", sizeBytes := 32 }] }
    disasm :=
      "0000000000002040 <fc_overlap_load>:\n" ++
      "    2040:\t48 83 ec 18          \tsub    $0x18,%rsp\n" ++
      "    2044:\t48 8b 07             \tmov    (%rdi),%rax\n" ++
      "    2047:\t48 89 44 24 08       \tmov    %rax,0x8(%rsp)\n" ++
      "    204c:\t8b 44 24 0c          \tmov    0xc(%rsp),%eax\n" ++
      "    2050:\t48 c7 44 24 08 00 00 \tmovq   $0x0,0x8(%rsp)\n" ++
      "    2057:\t00 00 \n" ++
      "    2059:\t48 83 c4 18          \tadd    $0x18,%rsp\n" ++
      "    205d:\t85 c0                \ttest   %eax,%eax\n" ++
      "    205f:\t74 01                \tje     2062 <fc_overlap_load+0x22>\n" ++
      "    2061:\tc3                   \tret\n" ++
      "    2062:\tc3                   \tret\n"
    expectClean := false
    expectedKinds := ["secret-branch"]
  },
  -- B (registers): an 8-bit write must not clear the rest of a secret register.
  {
    name := "x86_64/fc_narrow_reg_write"
    isa := .x86_64
    spec := { symbol := "fc_narrow_reg_write", objShapes := [{ reg := "rdi", sizeBytes := 32 }] }
    disasm :=
      "0000000000002070 <fc_narrow_reg_write>:\n" ++
      "    2070:\t48 8b 07             \tmov    (%rdi),%rax\n" ++
      "    2073:\tb0 00                \tmov    $0x0,%al\n" ++
      "    2075:\t48 85 c0             \ttest   %rax,%rax\n" ++
      "    2078:\t74 01                \tje     207b <fc_narrow_reg_write+0xb>\n" ++
      "    207a:\tc3                   \tret\n" ++
      "    207b:\tc3                   \tret\n"
    expectClean := false
    expectedKinds := ["secret-branch"]
  },
  -- C: the result of an unknown callee is secret.
  {
    name := "x86_64/fc_call_result"
    isa := .x86_64
    spec := { symbol := "fc_call_result", objShapes := [{ reg := "rdi", sizeBytes := 32 }] }
    disasm :=
      "0000000000002080 <fc_call_result>:\n" ++
      "    2080:\t48 83 ec 08          \tsub    $0x8,%rsp\n" ++
      "    2084:\te8 77 0f 00 00       \tcall   3000 <fc_ext>\n" ++
      "    2089:\t48 83 c4 08          \tadd    $0x8,%rsp\n" ++
      "    208d:\t48 85 c0             \ttest   %rax,%rax\n" ++
      "    2090:\t74 01                \tje     2093 <fc_call_result+0x13>\n" ++
      "    2092:\tc3                   \tret\n" ++
      "    2093:\tc3                   \tret\n"
    expectClean := false
    expectedKinds := ["secret-branch"]
  },
  -- C: an unknown callee may fill a stack slot whose address it was given.
  {
    name := "x86_64/fc_call_out_param"
    isa := .x86_64
    spec := { symbol := "fc_call_out_param", objShapes := [{ reg := "rdi", sizeBytes := 32 }] }
    disasm :=
      "00000000000020a0 <fc_call_out_param>:\n" ++
      "    20a0:\t48 83 ec 18          \tsub    $0x18,%rsp\n" ++
      "    20a4:\t48 8d 74 24 08       \tlea    0x8(%rsp),%rsi\n" ++
      "    20a9:\te8 52 0f 00 00       \tcall   3000 <fc_ext>\n" ++
      "    20ae:\t48 8b 4c 24 08       \tmov    0x8(%rsp),%rcx\n" ++
      "    20b3:\t48 83 c4 18          \tadd    $0x18,%rsp\n" ++
      "    20b7:\t48 85 c9             \ttest   %rcx,%rcx\n" ++
      "    20ba:\t74 01                \tje     20bd <fc_call_out_param+0x1d>\n" ++
      "    20bc:\tc3                   \tret\n" ++
      "    20bd:\tc3                   \tret\n"
    expectClean := false
    expectedKinds := ["secret-branch"]
  },
  -- C: allowlisted allocators return a public pointer (NULL check is fine).
  {
    name := "x86_64/fc_alloc_result_public"
    isa := .x86_64
    spec := { symbol := "fc_alloc_result_public", pubRegs := ["rdi"] }
    disasm :=
      "00000000000020c0 <fc_alloc_result_public>:\n" ++
      "    20c0:\t48 83 ec 08          \tsub    $0x8,%rsp\n" ++
      "    20c4:\te8 67 ef ff ff       \tcall   1030 <malloc@plt>\n" ++
      "    20c9:\t48 83 c4 08          \tadd    $0x8,%rsp\n" ++
      "    20cd:\t48 85 c0             \ttest   %rax,%rax\n" ++
      "    20d0:\t74 01                \tje     20d3 <fc_alloc_result_public+0x13>\n" ++
      "    20d2:\tc3                   \tret\n" ++
      "    20d3:\tc3                   \tret\n"
    expectClean := true
  },
  -- D: pointer + public register still points into the secret object.
  {
    name := "x86_64/fc_ptr_add_reg"
    isa := .x86_64
    spec := { symbol := "fc_ptr_add_reg", pubRegs := ["rsi"], objShapes := [{ reg := "rdi", sizeBytes := 32 }] }
    disasm :=
      "00000000000020e0 <fc_ptr_add_reg>:\n" ++
      "    20e0:\t48 89 f8             \tmov    %rdi,%rax\n" ++
      "    20e3:\t48 01 f0             \tadd    %rsi,%rax\n" ++
      "    20e6:\t48 8b 00             \tmov    (%rax),%rax\n" ++
      "    20e9:\t48 85 c0             \ttest   %rax,%rax\n" ++
      "    20ec:\t74 01                \tje     20ef <fc_ptr_add_reg+0xf>\n" ++
      "    20ee:\tc3                   \tret\n" ++
      "    20ef:\tc3                   \tret\n"
    expectClean := false
    expectedKinds := ["secret-branch"]
  },
  -- D: lea with an index.
  {
    name := "x86_64/fc_lea_index"
    isa := .x86_64
    spec := { symbol := "fc_lea_index", pubRegs := ["rsi"], objShapes := [{ reg := "rdi", sizeBytes := 32 }] }
    disasm :=
      "0000000000002100 <fc_lea_index>:\n" ++
      "    2100:\t48 8d 04 f7          \tlea    (%rdi,%rsi,8),%rax\n" ++
      "    2104:\t48 8b 00             \tmov    (%rax),%rax\n" ++
      "    2107:\t48 85 c0             \ttest   %rax,%rax\n" ++
      "    210a:\t74 01                \tje     210d <fc_lea_index+0xd>\n" ++
      "    210c:\tc3                   \tret\n" ++
      "    210d:\tc3                   \tret\n"
    expectClean := false
    expectedKinds := ["secret-branch"]
  },
  -- D: two paths reach a load with the same pointer at different offsets.
  {
    name := "x86_64/fc_ptr_join"
    isa := .x86_64
    spec := { symbol := "fc_ptr_join", pubRegs := ["rsi"], objShapes := [{ reg := "rdi", sizeBytes := 32 }] }
    disasm :=
      "0000000000002120 <fc_ptr_join>:\n" ++
      "    2120:\t48 89 f8             \tmov    %rdi,%rax\n" ++
      "    2123:\teb 0b                \tjmp    2130 <fc_ptr_join+0x10>\n" ++
      "    2125:\t48 8b 10             \tmov    (%rax),%rdx\n" ++
      "    2128:\t48 85 d2             \ttest   %rdx,%rdx\n" ++
      "    212b:\t74 01                \tje     212e <fc_ptr_join+0xe>\n" ++
      "    212d:\tc3                   \tret\n" ++
      "    212e:\tc3                   \tret\n" ++
      "    212f:\t90                   \tnop\n" ++
      "    2130:\t48 85 f6             \ttest   %rsi,%rsi\n" ++
      "    2133:\t74 f0                \tje     2125 <fc_ptr_join+0x5>\n" ++
      "    2135:\t48 83 c0 08          \tadd    $0x8,%rax\n" ++
      "    2139:\teb ea                \tjmp    2125 <fc_ptr_join+0x5>\n"
    expectClean := false
    expectedKinds := ["secret-branch"]
  },
  -- D: zero stores through a pointer at an unknown offset do not count as a wipe.
  {
    name := "x86_64/fc_wipe_unknown_offset"
    isa := .x86_64
    spec := {
      symbol := "fc_wipe_unknown_offset", pubRegs := ["rsi"],
      objShapes := [{ reg := "rdi", sizeBytes := 32 }], expectWipeBytes := 32
    }
    disasm :=
      "0000000000002140 <fc_wipe_unknown_offset>:\n" ++
      "    2140:\t48 8d 04 f7          \tlea    (%rdi,%rsi,8),%rax\n" ++
      "    2144:\t48 c7 00 00 00 00 00 \tmovq   $0x0,(%rax)\n" ++
      "    214b:\t48 c7 40 08 00 00 00 \tmovq   $0x0,0x8(%rax)\n" ++
      "    2152:\t00 \n" ++
      "    2153:\t48 c7 40 10 00 00 00 \tmovq   $0x0,0x10(%rax)\n" ++
      "    215a:\t00 \n" ++
      "    215b:\t48 c7 40 18 00 00 00 \tmovq   $0x0,0x18(%rax)\n" ++
      "    2162:\t00 \n" ++
      "    2163:\te9 c8 ee ff ff       \tjmp    1030 <free@plt>\n"
    expectClean := false
    expectedKinds := ["missing-wipe"]
  },
  -- E: a load through a pointer the manifest does not describe is secret.
  {
    name := "x86_64/fc_untracked_load"
    isa := .x86_64
    spec := { symbol := "fc_untracked_load", pubRegs := ["rsi"], objShapes := [{ reg := "rdi", sizeBytes := 32 }] }
    disasm :=
      "0000000000002170 <fc_untracked_load>:\n" ++
      "    2170:\t48 8b 0e             \tmov    (%rsi),%rcx\n" ++
      "    2173:\t48 85 c9             \ttest   %rcx,%rcx\n" ++
      "    2176:\t74 01                \tje     2179 <fc_untracked_load+0x9>\n" ++
      "    2178:\tc3                   \tret\n" ++
      "    2179:\tc3                   \tret\n"
    expectClean := false
    expectedKinds := ["secret-branch"]
  },
  -- E: a secret stored through an untracked pointer is reported even without a reload.
  {
    name := "x86_64/fc_untracked_store"
    isa := .x86_64
    spec := { symbol := "fc_untracked_store", pubRegs := ["rsi"], objShapes := [{ reg := "rdi", sizeBytes := 32 }] }
    disasm :=
      "0000000000002180 <fc_untracked_store>:\n" ++
      "    2180:\t48 8b 07             \tmov    (%rdi),%rax\n" ++
      "    2183:\t48 89 06             \tmov    %rax,(%rsi)\n" ++
      "    2186:\t31 c0                \txor    %eax,%eax\n" ++
      "    2188:\tc3                   \tret\n"
    expectClean := false
    expectedKinds := ["untracked-secret-store"]
  },
  -- E: rip-relative global data stays public.
  {
    name := "x86_64/fc_global_load_public"
    isa := .x86_64
    spec := { symbol := "fc_global_load_public", objShapes := [{ reg := "rdi", sizeBytes := 32 }] }
    disasm :=
      "0000000000002190 <fc_global_load_public>:\n" ++
      "    2190:\t48 8b 05 69 1e 00 00 \tmov    0x1e69(%rip),%rax        # 4000 <fc_flag>\n" ++
      "    2197:\t48 85 c0             \ttest   %rax,%rax\n" ++
      "    219a:\t74 01                \tje     219d <fc_global_load_public+0xd>\n" ++
      "    219c:\tc3                   \tret\n" ++
      "    219d:\tc3                   \tret\n"
    expectClean := true
  },
  -- Fail closed: a line inside the symbol that is not an instruction.
  {
    name := "x86_64/fc_unparsed_line"
    isa := .x86_64
    spec := { symbol := "fc_unparsed_line", secretRegs := ["rdi"] }
    disasm :=
      "00000000000021a0 <fc_unparsed_line>:\n" ++
      "    21a0:\t48 89 f8             \tmov    %rdi,%rax\n" ++
      "\t(disassembler gave up here)\n" ++
      "    21a6:\tc3                   \tret\n"
    expectClean := false
    expectedKinds := ["unparsed-line"]
  },
  -- Fail closed: an instruction the transfer function has no model for.
  {
    name := "x86_64/fc_unmodelled_insn"
    isa := .x86_64
    spec := { symbol := "fc_unmodelled_insn", secretRegs := ["rdi"] }
    disasm :=
      "00000000000021b0 <fc_unmodelled_insn>:\n" ++
      "    21b0:\t0f 31                \trdtsc\n" ++
      "    21b2:\tc3                   \tret\n"
    expectClean := false
    expectedKinds := ["unmodelled-instruction"]
  },
  -- Fail closed: indirect jump through a secret register.
  {
    name := "x86_64/fc_secret_indirect_jmp"
    isa := .x86_64
    spec := { symbol := "fc_secret_indirect_jmp", objShapes := [{ reg := "rdi", sizeBytes := 32 }] }
    disasm :=
      "00000000000021c0 <fc_secret_indirect_jmp>:\n" ++
      "    21c0:\t48 8b 07             \tmov    (%rdi),%rax\n" ++
      "    21c3:\tff e0                \tjmp    *%rax\n"
    expectClean := false
    expectedKinds := ["secret-indirect-branch"]
  },
  -- Fail closed: sbb reads the (secret) carry flag.
  {
    name := "x86_64/fc_sbb_secret_carry"
    isa := .x86_64
    spec := { symbol := "fc_sbb_secret_carry", pubRegs := ["rsi"], objShapes := [{ reg := "rdi", sizeBytes := 32 }] }
    disasm :=
      "00000000000021d0 <fc_sbb_secret_carry>:\n" ++
      "    21d0:\t48 3b 37             \tcmp    (%rdi),%rsi\n" ++
      "    21d3:\t19 c0                \tsbb    %eax,%eax\n" ++
      "    21d5:\t85 c0                \ttest   %eax,%eax\n" ++
      "    21d7:\t74 01                \tje     21da <fc_sbb_secret_carry+0xa>\n" ++
      "    21d9:\tc3                   \tret\n" ++
      "    21da:\tc3                   \tret\n"
    expectClean := false
    expectedKinds := ["secret-branch"]
  },
  -- ARM64 equivalents of C, D, E.
  {
    name := "arm64/fc_call_result"
    isa := .arm64
    spec := { symbol := "fc_call_result", objShapes := [{ reg := "x0", sizeBytes := 32 }] }
    disasm :=
      "0000000100002000 <_fc_call_result>:\n" ++
      "100002000: a9bf7bfd    \tstp\tx29, x30, [sp, #-0x10]!\n" ++
      "100002004: 94000400    \tbl\t0x100003004 <_fc_ext>\n" ++
      "100002008: a8c17bfd    \tldp\tx29, x30, [sp], #0x10\n" ++
      "10000200c: b4000040    \tcbz\tx0, 0x100002014 <_fc_call_result+0x14>\n" ++
      "100002010: d65f03c0    \tret\n" ++
      "100002014: d65f03c0    \tret\n"
    expectClean := false
    expectedKinds := ["secret-branch"]
  },
  {
    name := "arm64/fc_ptr_add_reg"
    isa := .arm64
    spec := { symbol := "fc_ptr_add_reg", pubRegs := ["x1"], objShapes := [{ reg := "x0", sizeBytes := 32 }] }
    disasm :=
      "0000000100002020 <_fc_ptr_add_reg>:\n" ++
      "100002020: 8b010008    \tadd\tx8, x0, x1\n" ++
      "100002024: f9400109    \tldr\tx9, [x8]\n" ++
      "100002028: b4000049    \tcbz\tx9, 0x100002030 <_fc_ptr_add_reg+0x10>\n" ++
      "10000202c: d65f03c0    \tret\n" ++
      "100002030: d65f03c0    \tret\n"
    expectClean := false
    expectedKinds := ["secret-branch"]
  },
  {
    name := "arm64/fc_untracked_load"
    isa := .arm64
    spec := { symbol := "fc_untracked_load", pubRegs := ["x1"], objShapes := [{ reg := "x0", sizeBytes := 32 }] }
    disasm :=
      "0000000100002040 <_fc_untracked_load>:\n" ++
      "100002040: f9400029    \tldr\tx9, [x1]\n" ++
      "100002044: b4000049    \tcbz\tx9, 0x10000204c <_fc_untracked_load+0xc>\n" ++
      "100002048: d65f03c0    \tret\n" ++
      "10000204c: d65f03c0    \tret\n"
    expectClean := false
    expectedKinds := ["secret-branch"]
  },
  -- ==================== ARM64 MACH-O STUB RESOLUTION (issue #4) ====================
  -- Non-tail `bl` to `_free` mis-labelled `<_malloc+0x...>` by objdump, resolved via stub table.
  {
    name := "arm64/macho_nontail_bl_free"
    isa := .arm64
    spec := {
      symbol := "bc_wipe_nontail_free",
      objShapes := [{ reg := "x0", sizeBytes := 32, secretOffsets := [0, 8, 16, 24] }],
      expectWipeBytes := 32
    }
    disasm :=
      "0000000100000410 <_bc_wipe_nontail_free>:\n" ++
      "100000410: a9bf7bfd    \tstp\tx29, x30, [sp, #-0x10]!\n" ++
      "100000414: 910003fd    \tmov\tx29, sp\n" ++
      "100000418: f900001f    \tstr\txzr, [x0]\n" ++
      "10000041c: f900041f    \tstr\txzr, [x0, #0x8]\n" ++
      "100000420: f900081f    \tstr\txzr, [x0, #0x10]\n" ++
      "100000424: f9000c1f    \tstr\txzr, [x0, #0x18]\n" ++
      "100000428: 94000030    \tbl\t0x1000004e8 <_malloc+0x1000004e8>\n" ++
      "10000042c: 52800020    \tmov\tw0, #0x1\n" ++
      "100000430: a8c17bfd    \tldp\tx29, x30, [sp], #0x10\n" ++
      "100000434: d65f03c0    \tret\n"
    stubs := {
      entries := [(0x1000004dc, "_abort"), (0x1000004e8, "_free"), (0x1000004f4, "_malloc")]
      ranges  := [(0x1000004dc, 0x100000500)]
    }
    expectClean := true
  },
  -- Non-tail `bl` to `_free` BEFORE wipe (use-after-free): must catch `missing-wipe` at `bl`.
  {
    name := "arm64/macho_uaf_wipe_after_free"
    isa := .arm64
    spec := {
      symbol := "bc_uaf_wipe_after_free",
      objShapes := [{ reg := "x0", sizeBytes := 32, secretOffsets := [0, 8, 16, 24] }],
      expectWipeBytes := 32
    }
    disasm :=
      "0000000100000438 <_bc_uaf_wipe_after_free>:\n" ++
      "100000438: a9be4ff4    \tstp\tx20, x19, [sp, #-0x20]!\n" ++
      "10000043c: a9017bfd    \tstp\tx29, x30, [sp, #0x10]\n" ++
      "100000440: 910043fd    \tadd\tx29, sp, #0x10\n" ++
      "100000444: aa0003f3    \tmov\tx19, x0\n" ++
      "100000448: 94000028    \tbl\t0x1000004e8 <_malloc+0x1000004e8>\n" ++
      "10000044c: f900027f    \tstr\txzr, [x19]\n" ++
      "100000450: f900067f    \tstr\txzr, [x19, #0x8]\n" ++
      "100000454: f9000a7f    \tstr\txzr, [x19, #0x10]\n" ++
      "100000458: f9000e7f    \tstr\txzr, [x19, #0x18]\n" ++
      "10000045c: 52800020    \tmov\tw0, #0x1\n" ++
      "100000460: a9417bfd    \tldp\tx29, x30, [sp, #0x10]\n" ++
      "100000464: a8c24ff4    \tldp\tx20, x19, [sp], #0x20\n" ++
      "100000468: d65f03c0    \tret\n"
    stubs := {
      entries := [(0x1000004dc, "_abort"), (0x1000004e8, "_free"), (0x1000004f4, "_malloc")]
      ranges  := [(0x1000004dc, 0x100000500)]
    }
    expectClean := false
    expectedKinds := ["missing-wipe"]
  },
  -- Non-tail `bl` to `_malloc` mis-labelled `<_malloc+0x...>` resolves to `_malloc` (public return).
  {
    name := "arm64/macho_nontail_bl_malloc"
    isa := .arm64
    spec := { symbol := "bc_alloc_null_check", pubRegs := ["x0"] }
    disasm :=
      "0000000100000470 <_bc_alloc_null_check>:\n" ++
      "100000470: a9bf7bfd    \tstp\tx29, x30, [sp, #-0x10]!\n" ++
      "100000474: 910003fd    \tmov\tx29, sp\n" ++
      "100000478: 9400001f    \tbl\t0x1000004f4 <_malloc+0x1000004f4>\n" ++
      "10000047c: b4000040    \tcbz\tx0, 0x100000484 <_bc_alloc_null_check+0x14>\n" ++
      "100000480: 9400001a    \tbl\t0x1000004e8 <_malloc+0x1000004e8>\n" ++
      "100000484: a8c17bfd    \tldp\tx29, x30, [sp], #0x10\n" ++
      "100000488: d65f03c0    \tret\n"
    stubs := {
      entries := [(0x1000004dc, "_abort"), (0x1000004e8, "_free"), (0x1000004f4, "_malloc")]
      ranges  := [(0x1000004dc, 0x100000500)]
    }
    expectClean := true
  },
  -- Non-tail `bl` to `_abort` mis-labelled `<_malloc+0x...>` resolves to `_abort` (`assert-call`).
  {
    name := "arm64/macho_nontail_bl_abort"
    isa := .arm64
    spec := { symbol := "bc_call_abort_stub", pubRegs := ["x0"] }
    disasm :=
      "0000000100000490 <_bc_call_abort_stub>:\n" ++
      "100000490: a9bf7bfd    \tstp\tx29, x30, [sp, #-0x10]!\n" ++
      "100000494: 910003fd    \tmov\tx29, sp\n" ++
      "100000498: 94000011    \tbl\t0x1000004dc <_malloc+0x1000004dc>\n"
    stubs := {
      entries := [(0x1000004dc, "_abort"), (0x1000004e8, "_free"), (0x1000004f4, "_malloc")]
      ranges  := [(0x1000004dc, 0x100000500)]
    }
    expectClean := false
    expectedKinds := ["assert-call"]
  },
  -- Unlabelled bare-address `bl 0x1000004e8` resolves via stub table.
  {
    name := "arm64/macho_bare_addr_stub"
    isa := .arm64
    spec := {
      symbol := "bc_wipe_bare_stub",
      objShapes := [{ reg := "x0", sizeBytes := 32, secretOffsets := [0, 8, 16, 24] }],
      expectWipeBytes := 32
    }
    disasm :=
      "00000001000004a0 <_bc_wipe_bare_stub>:\n" ++
      "1000004a0: a9bf7bfd    \tstp\tx29, x30, [sp, #-0x10]!\n" ++
      "1000004a4: f900001f    \tstr\txzr, [x0]\n" ++
      "1000004a8: f900041f    \tstr\txzr, [x0, #0x8]\n" ++
      "1000004ac: f900081f    \tstr\txzr, [x0, #0x10]\n" ++
      "1000004b0: f9000c1f    \tstr\txzr, [x0, #0x18]\n" ++
      "1000004b4: 9400000d    \tbl\t0x1000004e8\n" ++
      "1000004b8: a8c17bfd    \tldp\tx29, x30, [sp], #0x10\n" ++
      "1000004bc: d65f03c0    \tret\n"
    stubs := {
      entries := [(0x1000004e8, "_free")]
      ranges  := [(0x1000004dc, 0x100000500)]
    }
    expectClean := true
  },
  -- Fail closed: an unresolved stub address inside `__stubs` must NOT keep objdump's `<_malloc>` label.
  {
    name := "arm64/macho_unresolved_stub_fc"
    isa := .arm64
    spec := { symbol := "bc_unresolved_stub", pubRegs := ["x0"] }
    disasm :=
      "00000001000004c0 <_bc_unresolved_stub>:\n" ++
      "1000004c0: a9bf7bfd    \tstp\tx29, x30, [sp, #-0x10]!\n" ++
      "1000004c4: 94000009    \tbl\t0x1000004f4 <_malloc>\n" ++
      "1000004c8: b4000040    \tcbz\tx0, 0x1000004d0 <_bc_unresolved_stub+0x10>\n" ++
      "1000004cc: a8c17bfd    \tldp\tx29, x30, [sp], #0x10\n" ++
      "1000004d0: d65f03c0    \tret\n"
    stubs := {
      entries := []
      ranges  := [(0x1000004dc, 0x100000500)]
    }
    expectClean := false
    expectedKinds := ["secret-branch"]
  },
  -- ==================== DOIT/DIT VENDOR ALIGNMENT & SHIFT COUNTS (issue #5) ====================
  -- x86-64: public shift counts (%cl, immediate, shlx/shrx, shld) on secret values are CLEAN.
  {
    name := "x86_64/clean_public_shifts"
    isa := .x86_64
    spec := { symbol := "bc_clean_pub_shifts", secretRegs := ["rdi"], pubRegs := ["rsi", "rdx"] }
    disasm :=
      "0000000000003000 <bc_clean_pub_shifts>:\n" ++
      "    3000:\t89 f1                \tmovl   %esi,%ecx\n" ++
      "    3002:\t48 d3 e7             \tshlq   %cl,%rdi\n" ++
      "    3005:\t48 d3 ef             \tshrq   %cl,%rdi\n" ++
      "    3008:\t48 d3 ff             \tsarq   %cl,%rdi\n" ++
      "    300b:\t48 d3 c7             \trolq   %cl,%rdi\n" ++
      "    300e:\t48 d3 cf             \trorq   %cl,%rdi\n" ++
      "    3011:\t48 0f a5 d7          \tshldq  %cl,%rdx,%rdi\n" ++
      "    3015:\t48 c1 e7 07          \tshlq   $0x7,%rdi\n" ++
      "    3019:\t48 d1 ef             \tshrq   %rdi\n" ++
      "    301c:\tc4 e2 c9 f7 c7       \tshlxq  %rsi,%rdi,%rax\n" ++
      "    3021:\tc4 e2 cb f7 c0       \tshrxq  %rsi,%rax,%rax\n" ++
      "    3026:\tc3                   \tretq\n"
    expectClean := true
  },
  -- x86-64: newly added Intel DOIT CMOV{O,NO,P,NP} + CQO + audited structural ops are CLEAN.
  {
    name := "x86_64/clean_doit_cmov_cqo_struct"
    isa := .x86_64
    spec := { symbol := "bc_clean_doit_cmov", secretRegs := ["rdi", "rsi"] }
    disasm :=
      "0000000000003030 <bc_clean_doit_cmov>:\n" ++
      "    3030:\tf3 0f 1e fa          \tendbr64\n" ++
      "    3034:\t48 89 f8             \tmovq   %rdi,%rax\n" ++
      "    3037:\t48 99                \tcqto\n" ++
      "    3039:\t48 01 f0             \taddq   %rsi,%rax\n" ++
      "    303c:\t48 0f 40 c6          \tcmovoq %rsi,%rax\n" ++
      "    3040:\t48 0f 41 c7          \tcmovnoq %rdi,%rax\n" ++
      "    3044:\t48 0f 4a c2          \tcmovpq %rdx,%rax\n" ++
      "    3048:\t48 0f 4b c6          \tcmovnpq %rsi,%rax\n" ++
      "    304c:\t66 0f 1f 44 00 00    \tnopw   0x0(%rax,%rax,1)\n" ++
      "    3052:\t0f ae e8             \tlfence\n" ++
      "    3055:\tf8                   \tclc\n" ++
      "    3056:\tc3                   \tretq\n"
    expectClean := true
  },
  -- x86-64: secret shift count in %cl (`shl`/`shr`/`sar`/`sal`/`rol`/`ror`) MUST FAIL.
  {
    name := "x86_64/mut_secret_shift_cl"
    isa := .x86_64
    spec := { symbol := "bc_mut_shift_cl", secretRegs := ["rdi", "rsi"] }
    disasm :=
      "0000000000003060 <bc_mut_shift_cl>:\n" ++
      "    3060:\t48 89 f1             \tmovq   %rsi,%rcx\n" ++
      "    3063:\t48 d3 e7             \tshlq   %cl,%rdi\n" ++
      "    3066:\t48 89 f8             \tmovq   %rdi,%rax\n" ++
      "    3069:\tc3                   \tretq\n"
    expectClean := false
    expectedKinds := ["secret-shift-count"]
  },
  -- x86-64: secret shift count on a PUBLIC value MUST STILL FAIL.
  {
    name := "x86_64/mut_secret_shift_pub_val"
    isa := .x86_64
    spec := { symbol := "bc_mut_shift_pub_val", secretRegs := ["rsi"], pubRegs := ["rdi"] }
    disasm :=
      "0000000000003070 <bc_mut_shift_pub_val>:\n" ++
      "    3070:\t48 89 f1             \tmovq   %rsi,%rcx\n" ++
      "    3073:\t48 d3 ef             \tshrq   %cl,%rdi\n" ++
      "    3076:\t48 89 f8             \tmovq   %rdi,%rax\n" ++
      "    3079:\tc3                   \tretq\n"
    expectClean := false
    expectedKinds := ["secret-shift-count"]
  },
  -- x86-64: secret rotate count (`rolq %cl`) and 2-op implicit-%cl `shldq` MUST FAIL.
  {
    name := "x86_64/mut_secret_rol_and_shld"
    isa := .x86_64
    spec := { symbol := "bc_mut_rol_shld", secretRegs := ["rdi", "rsi"], pubRegs := ["rdx"] }
    disasm :=
      "0000000000003080 <bc_mut_rol_shld>:\n" ++
      "    3080:\t48 89 f1             \tmovq   %rsi,%rcx\n" ++
      "    3083:\t48 d3 c7             \trolq   %cl,%rdi\n" ++
      "    3086:\t48 0f a5 d7          \tshldq  %rdx,%rdi\n" ++
      "    308a:\t48 89 f8             \tmovq   %rdi,%rax\n" ++
      "    308d:\tc3                   \tretq\n"
    expectClean := false
    expectedKinds := ["secret-shift-count"]
  },
  -- x86-64: BMI2 `shlxq`/`shrxq` with secret count register MUST FAIL.
  {
    name := "x86_64/mut_secret_shlx_shrx"
    isa := .x86_64
    spec := { symbol := "bc_mut_shlx_cnt", secretRegs := ["rsi"], pubRegs := ["rdi"] }
    disasm :=
      "0000000000003090 <bc_mut_shlx_cnt>:\n" ++
      "    3090:\tc4 e2 c9 f7 c7       \tshlxq  %rsi,%rdi,%rax\n" ++
      "    3095:\tc4 e2 cb f7 c0       \tshrxq  %rsi,%rax,%rax\n" ++
      "    309a:\tc3                   \tretq\n"
    expectClean := false
    expectedKinds := ["secret-shift-count"]
  },
  -- x86-64: removed non-DOIT scalar ops (`sarx`, `bextr`, `blsi`, `cdqe`) on secrets MUST FAIL `non-doit`.
  {
    name := "x86_64/mut_removed_non_doit_sarx"
    isa := .x86_64
    spec := { symbol := "bc_mut_sarx", secretRegs := ["rdi"], pubRegs := ["rsi"] }
    disasm :=
      "00000000000030a0 <bc_mut_sarx>:\n" ++
      "    30a0:\tc4 e2 ca f7 c7       \tsarxq  %rsi,%rdi,%rax\n" ++
      "    30a5:\tc3                   \tretq\n"
    expectClean := false
    expectedKinds := ["non-doit"]
  },
  {
    name := "x86_64/mut_removed_non_doit_bextr"
    isa := .x86_64
    spec := { symbol := "bc_mut_bextr", secretRegs := ["rdi"], pubRegs := ["rsi"] }
    disasm :=
      "00000000000030b0 <bc_mut_bextr>:\n" ++
      "    30b0:\tc4 e2 c8 f7 c7       \tbextrq %rsi,%rdi,%rax\n" ++
      "    30b5:\tc3                   \tretq\n"
    expectClean := false
    expectedKinds := ["non-doit"]
  },
  {
    name := "x86_64/mut_removed_non_doit_cdqe"
    isa := .x86_64
    spec := { symbol := "bc_mut_cdqe", secretRegs := ["rdi"] }
    disasm :=
      "00000000000030c0 <bc_mut_cdqe>:\n" ++
      "    30c0:\t48 89 f8             \tmovq   %rdi,%rax\n" ++
      "    30c3:\t48 98                \tcltq\n" ++
      "    30c5:\tc3                   \tretq\n"
    expectClean := false
    expectedKinds := ["non-doit"]
  },
  -- ARM64: public shift counts (immediate + register `lsl`/`lsrv`/`asrv`/`rorv`) on secrets are CLEAN.
  {
    name := "arm64/clean_public_shifts"
    isa := .arm64
    spec := { symbol := "bc_clean_pub_shifts", secretRegs := ["x0"], pubRegs := ["x1"] }
    disasm :=
      "0000000100003000 <_bc_clean_pub_shifts>:\n" ++
      "100003000: 9ac12008    \tlsl\tx8, x0, x1\n" ++
      "100003004: 9ac12509    \tlsrv\tx9, x8, x1\n" ++
      "100003008: 9ac1292a    \tasrv\tx10, x9, x1\n" ++
      "10000300c: 9ac12d4b    \trorv\tx11, x10, x1\n" ++
      "100003010: ca401d60    \teor\tx0, x11, x0, lsr #7\n" ++
      "100003014: d65f03c0    \tret\n"
    expectClean := true
  },
  -- ARM64: Arm A64 2026-09 DIT additions (`clz`/`cls`/`ctz`/`cnt`/`abs`/`smax`/`crc32x`) +
  -- non-DIT constant materialization (`movz`/`movn`/`adrp`/literal `ldr`) overwriting a secret reg are CLEAN.
  {
    name := "arm64/clean_dit_2026_09_and_const"
    isa := .arm64
    spec := { symbol := "bc_clean_dit_2026_09", secretRegs := ["x0", "x1"] }
    disasm :=
      "0000000100003020 <_bc_clean_dit_2026_09>:\n" ++
      "100003020: d503233f    \tpaciasp\n" ++
      "100003024: d503245f    \tbti\tc\n" ++
      "100003028: dac01008    \tclz\tx8, x0\n" ++
      "10000302c: dac01409    \tcls\tx9, x0\n" ++
      "100003030: dac0180a    \tctz\tx10, x0\n" ++
      "100003034: dac01c0b    \tcnt\tx11, x0\n" ++
      "100003038: dac0200c    \tabs\tx12, x0\n" ++
      "10000303c: 9ac1600d    \tsmax\tx13, x0, x1\n" ++
      "100003040: 9ac14c0e    \tcrc32x\tw14, w0, x1\n" ++
      "100003044: d2824680    \tmovz\tx0, #0x1234\n" ++
      "100003048: 92800001    \tmovn\tx1, #0x0\n" ++
      "10000304c: 90000002    \tadrp\tx2, 0x100004000\n" ++
      "100003050: 58000100    \tldr\tx0, 0x100003070 <const_pool>\n" ++
      "100003054: ca080000    \teor\tx0, x0, x8\n" ++
      "100003058: ca090000    \teor\tx0, x0, x9\n" ++
      "10000305c: ca0a0000    \teor\tx0, x0, x10\n" ++
      "100003060: ca0b0000    \teor\tx0, x0, x11\n" ++
      "100003064: ca0c0000    \teor\tx0, x0, x12\n" ++
      "100003068: ca0d0000    \teor\tx0, x0, x13\n" ++
      "10000306c: ca0e0000    \teor\tx0, x0, x14\n" ++
      "100003070: d5033fbf    \tdmb\tish\n" ++
      "100003074: d50323bf    \tautiasp\n" ++
      "100003078: d65f03c0    \tret\n"
    expectClean := true
  },
  -- ARM64: secret shift count in `lsl`/`lsrv`/`asrv`/`rorv` (even on PUBLIC value) MUST FAIL.
  {
    name := "arm64/mut_secret_lsl_reg"
    isa := .arm64
    spec := { symbol := "bc_mut_lsl_reg", secretRegs := ["x0", "x1"] }
    disasm :=
      "0000000100003080 <_bc_mut_lsl_reg>:\n" ++
      "100003080: 9ac12000    \tlsl\tx0, x0, x1\n" ++
      "100003084: d65f03c0    \tret\n"
    expectClean := false
    expectedKinds := ["secret-shift-count"]
  },
  {
    name := "arm64/mut_secret_lsrv_asrv_rorv"
    isa := .arm64
    spec := { symbol := "bc_mut_var_shifts", secretRegs := ["x1"], pubRegs := ["x0"] }
    disasm :=
      "0000000100003090 <_bc_mut_var_shifts>:\n" ++
      "100003090: 9ac12408    \tlsrv\tx8, x0, x1\n" ++
      "100003094: 9ac12809    \tasrv\tx9, x0, x1\n" ++
      "100003098: 9ac12c0a    \trorv\tx10, x0, x1\n" ++
      "10000309c: ca090100    \teor\tx0, x8, x9\n" ++
      "1000030a0: ca0a0000    \teor\tx0, x0, x10\n" ++
      "1000030a4: d65f03c0    \tret\n"
    expectClean := false
    expectedKinds := ["secret-shift-count"]
  }
]

private def pushU16LE (bs : ByteArray) (v : Nat) : ByteArray :=
  (bs.push (UInt8.ofNat (v % 256))).push (UInt8.ofNat ((v / 256) % 256))

private def pushU32LE (bs : ByteArray) (v : Nat) : ByteArray :=
  pushU16LE (pushU16LE bs (v % 65536)) (v / 65536)

private def pushU64LE (bs : ByteArray) (v : Nat) : ByteArray :=
  pushU32LE (pushU32LE bs (v % 4294967296)) (v / 4294967296)

private def pushZeros (bs : ByteArray) (n : Nat) : ByteArray :=
  (List.replicate n (0 : UInt8)).foldl ByteArray.push bs

private def pushAscii (bs : ByteArray) (s : String) : ByteArray :=
  s.toList.foldl (fun acc c => acc.push (UInt8.ofNat c.toNat)) bs

private def mkSyntheticElf (eType eMachine : Nat) : ByteArray :=
  let b0 := ByteArray.mk #[0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0]
  let b1 := pushZeros b0 8
  pushU16LE (pushU16LE b1 eType) eMachine

private def mkSyntheticMachO64Header (cputype filetype ncmds sizeofcmds : Nat) : ByteArray :=
  let b := pushU32LE ByteArray.empty 0xfeedfacf
  let b := pushU32LE b cputype
  let b := pushU32LE b 0
  let b := pushU32LE b filetype
  let b := pushU32LE b ncmds
  let b := pushU32LE b sizeofcmds
  let b := pushU32LE b 0
  pushU32LE b 0

/-- Minimal valid 64-bit arm64 Mach-O executable containing `LC_SEGMENT_64` with one
    `S_SYMBOL_STUBS` section (4 entries of stride 12 at `0x1000004dc`), `LC_SYMTAB`
    (`_abort`, `_free`, `_malloc`), and `LC_DYSYMTAB` (indices `0, 1, 2, INDIRECT_SYMBOL_LOCAL`). -/
private def mkSyntheticMachO64WithStubs : ByteArray :=
  -- Layout:
  --   0..32     : mach_header_64 (ncmds=3, sizeofcmds=152+24+80=256)
  --   32..184   : LC_SEGMENT_64 (cmdsize=152, 1 section_64 of 80 bytes)
  --   184..208  : LC_SYMTAB     (cmdsize=24, symoff=288, nsyms=3, stroff=352, strsize=24)
  --   208..288  : LC_DYSYMTAB   (cmdsize=80, indirectsymoff=336, nindirectsyms=4)
  --   288..336  : 3 x nlist_64  (48 bytes)
  --   336..352  : 4 x uint32_t indirect symbols (16 bytes)
  --   352..376  : string table  ("\0_abort\0_free\0_malloc\0\0", 24 bytes)
  let segCmdSize := 72 + 80
  let symtabCmdSize := 24
  let dysymtabCmdSize := 80
  let sizeofcmds := segCmdSize + symtabCmdSize + dysymtabCmdSize
  let symoff := 32 + sizeofcmds
  let indoff := symoff + 3 * 16
  let stroff := indoff + 4 * 4
  let strBytes :=
    let s := pushAscii (ByteArray.mk #[0]) "_abort"
    let s := s.push 0
    let s := pushAscii s "_free"
    let s := s.push 0
    let s := pushAscii s "_malloc"
    let s := s.push 0
    s.push 0
  -- mach_header_64 (cputype=CPU_TYPE_ARM64=0x0100000c, filetype=MH_EXECUTE=2)
  let b := mkSyntheticMachO64Header 0x0100000c 2 3 sizeofcmds
  -- LC_SEGMENT_64 (cmd=0x19, cmdsize=152, segname[16], vmaddr..initprot=40B, nsects=1, flags=0)
  let b := pushU32LE b 0x19
  let b := pushU32LE b segCmdSize
  let b := pushZeros b 56
  let b := pushU32LE b 1
  let b := pushU32LE b 0
  -- section_64 (80 bytes): sectname[16], segname[16], addr, size, offset, align, reloff, nreloc, flags, r1, r2, r3
  let b := pushZeros b 32
  let b := pushU64LE b 0x1000004dc   -- addr
  let b := pushU64LE b 48            -- size (4 stubs * 12 bytes)
  let b := pushU32LE b 0             -- offset
  let b := pushU32LE b 2             -- align
  let b := pushU32LE b 0             -- reloff
  let b := pushU32LE b 0             -- nreloc
  let b := pushU32LE b 0x80000408    -- flags (S_SYMBOL_STUBS = 0x8)
  let b := pushU32LE b 0             -- reserved1 (indirectStart)
  let b := pushU32LE b 12            -- reserved2 (stride)
  let b := pushU32LE b 0             -- reserved3
  -- LC_SYMTAB (cmd=0x2, cmdsize=24)
  let b := pushU32LE b 0x02
  let b := pushU32LE b symtabCmdSize
  let b := pushU32LE b symoff
  let b := pushU32LE b 3
  let b := pushU32LE b stroff
  let b := pushU32LE b strBytes.size
  -- LC_DYSYMTAB (cmd=0xb, cmdsize=80; indirectsymoff at +56, nindirectsyms at +60)
  let b := pushU32LE b 0x0b
  let b := pushU32LE b dysymtabCmdSize
  let b := pushZeros b 48
  let b := pushU32LE b indoff
  let b := pushU32LE b 4
  let b := pushZeros b 16
  -- 3 x nlist_64: n_strx=1 ("_abort"), 8 ("_free"), 14 ("_malloc")
  let b := pushZeros (pushU32LE b 1) 12
  let b := pushZeros (pushU32LE b 8) 12
  let b := pushZeros (pushU32LE b 14) 12
  -- 4 x indirect sym indices: 0, 1, 2, INDIRECT_SYMBOL_LOCAL (0x80000000)
  let b := pushU32LE b 0
  let b := pushU32LE b 1
  let b := pushU32LE b 2
  let b := pushU32LE b 0x80000000
  b ++ strBytes

private def runBinaryInspectorSelfTests : IO (Nat × Nat) := do
  let mut passed : Nat := 0
  let mut failed : Nat := 0
  let checkExpectErr (name : String) (bs : ByteArray) (substr : String) : IO Bool := do
    match inspectBinary bs with
    | .error e =>
      if (e.splitOn substr).length > 1 then
        IO.println s!"  [PASS] {padRight name 34} REFUSED — {e}"
        return true
      else
        IO.println s!"  [FAIL] {padRight name 34} unexpected error `{e}` (expected `{substr}`)"
        return false
    | .ok info =>
      IO.println s!"  [FAIL] {padRight name 34} unexpectedly accepted ({repr info})"
      return false
  let cases : List (String × ByteArray × String) := [
    ("binary/refuse_macho64_object", mkSyntheticMachO64Header 0x0100000c 1 0 0, "MH_OBJECT"),
    ("binary/refuse_macho32_object", pushZeros (pushU32LE (pushZeros (pushU32LE ByteArray.empty 0xfeedface) 8) 1) 12, "MH_OBJECT"),
    ("binary/refuse_macho_universal", pushZeros (ByteArray.mk #[0xca, 0xfe, 0xba, 0xbe]) 16, "universal"),
    ("binary/refuse_elf_relocatable", mkSyntheticElf 1 62, "ET_REL"),
    ("binary/refuse_ar_archive", pushAscii ByteArray.empty "!<arch>\n", "archive")
  ]
  for (name, bs, sub) in cases do
    if ← checkExpectErr name bs sub then passed := passed + 1 else failed := failed + 1
  -- Accepted ELF ET_EXEC
  match inspectBinary (mkSyntheticElf 2 62) with
  | .ok info =>
    if info.format == .elf && info.isa? == some .x86_64 then
      IO.println s!"  [PASS] {padRight "binary/accept_elf_exec" 34} ACCEPTED (elf, x86_64)"
      passed := passed + 1
    else
      IO.println s!"  [FAIL] {padRight "binary/accept_elf_exec" 34} unexpected info {repr info}"
      failed := failed + 1
  | .error e =>
    IO.println s!"  [FAIL] {padRight "binary/accept_elf_exec" 34} rejected: {e}"
    failed := failed + 1
  -- Accepted 64-bit Mach-O MH_EXECUTE with stub resolution
  match inspectBinary mkSyntheticMachO64WithStubs with
  | .ok info =>
    let ok :=
      info.format == .machO64 &&
      info.isa? == some .arm64 &&
      info.stubs.lookup? 0x1000004dc == some "_abort" &&
      info.stubs.lookup? 0x1000004e8 == some "_free" &&
      info.stubs.lookup? 0x1000004f4 == some "_malloc" &&
      info.stubs.lookup? 0x100000500 == none &&
      info.stubs.inStubSection 0x100000500 &&
      !info.stubs.inStubSection 0x10000050c
    if ok then
      IO.println s!"  [PASS] {padRight "binary/macho64_stub_table" 34} RESOLVED 3 stubs + 1 local unresolved"
      passed := passed + 1
    else
      IO.println s!"  [FAIL] {padRight "binary/macho64_stub_table" 34} unexpected stubs {repr info}"
      failed := failed + 1
  | .error e =>
    IO.println s!"  [FAIL] {padRight "binary/macho64_stub_table" 34} error: {e}"
    failed := failed + 1
  return (passed, failed)

private def readRepoDataFile (relPath : String) : IO (Except String String) := do
  if ← System.FilePath.pathExists relPath then
    return .ok (← IO.FS.readFile relPath)
  -- Fallback: resolve relative to `.lake/build/bin/lean-bincheck` (4 parents up -> repo root)
  try
    let appPath ← IO.appPath
    let mut cur := appPath
    for _ in [0:5] do
      match cur.parent with
      | some p =>
        let cand := p / relPath
        if ← cand.pathExists then
          return .ok (← IO.FS.readFile cand)
        cur := p
      | none => pure ()
    return .error s!"saved vendor list `{relPath}` not found (checked cwd and ancestors of `{appPath}`)"
  catch e =>
    return .error s!"failed to locate `{relPath}`: {e}"

private def runVendorListSelfTests : IO (Nat × Nat) := do
  let mut passed : Nat := 0
  let mut failed : Nat := 0
  match ← readRepoDataFile "data/intel-doit-2026-02-23.txt" with
  | .error e =>
    IO.println s!"  [FAIL] {padRight "vendor/intel_doit_2026_02_23" 34} {e}"
    failed := failed + 1
  | .ok txt =>
    match verifyIntelVendorList txt with
    | .ok (tot, cov, strEx, simdEx) =>
      IO.println s!"  [PASS] {padRight "vendor/intel_doit_2026_02_23" 34} SYNCED ({tot} = {cov} scalar + {strEx} string + {simdEx} simd)"
      passed := passed + 1
    | .error e =>
      IO.println s!"  [FAIL] {padRight "vendor/intel_doit_2026_02_23" 34} DRIFT — {e}"
      failed := failed + 1
  match ← readRepoDataFile "data/arm-a64-dit-2026-09.txt" with
  | .error e =>
    IO.println s!"  [FAIL] {padRight "vendor/arm_a64_dit_2026_09" 34} {e}"
    failed := failed + 1
  | .ok txt =>
    match verifyArmVendorList txt with
    | .ok (tot, cov, atomEx, vecEx) =>
      IO.println s!"  [PASS] {padRight "vendor/arm_a64_dit_2026_09" 34} SYNCED ({tot} = {cov} scalar + {atomEx} atomic + {vecEx} vector)"
      passed := passed + 1
    | .error e =>
      IO.println s!"  [FAIL] {padRight "vendor/arm_a64_dit_2026_09" 34} DRIFT — {e}"
      failed := failed + 1
  return (passed, failed)

private def runSelfTest : IO UInt32 := do
  IO.println "lean-bincheck self-test (x86-64 DOIT + ARM64 DIT + vendor lists + shifts + residue + Mach-O)"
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

  -- 2. Saved vendor DOIT/DIT allowlist sync verification
  let (vp, vf) ← runVendorListSelfTests
  passed := passed + vp
  failed := failed + vf

  -- 3. Binary container validation & Mach-O symbol-stub table parsing
  let (bp, bf) ← runBinaryInspectorSelfTests
  passed := passed + bp
  failed := failed + bf

  -- 4. Static ISA positive & negative controls (including Mach-O stub resolution)
  for tc in selfTestCases do
    let fns := (parseObjdump tc.isa tc.disasm).map (resolveFnStubs tc.stubs)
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
  let binaryBytes ←
    try
      IO.FS.readBinFile binaryPath
    catch e =>
      IO.eprintln s!"error: failed to read binary '{binaryPath}': {e}"
      return 1
  let binInfo ← match inspectBinary binaryBytes with
    | .ok info => pure info
    | .error e =>
      IO.eprintln s!"error: {binaryPath}: {e}"
      return 1
  let disasmText ← match ← runObjdump binaryPath with
    | .ok txt  => pure txt
    | .error e =>
      IO.eprintln s!"error: {e}"
      return 1
  let detectedIsa := binInfo.isa?.orElse (fun _ => detectIsaFromObjdump disasmText)
  let manifest ← match parseManifest manifestText (detectedIsa.getD .arm64) with
    | .ok m    => pure m
    | .error e =>
      IO.eprintln s!"error: failed to parse manifest '{manifestPath}': {e}"
      return 1
  let isa := opts.isaOverride.getD (detectedIsa.getD manifest.isa)
  let fns := (parseObjdump isa disasmText).map (resolveFnStubs binInfo.stubs)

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
          secretBranches := 0, secretAddrs := 0, secretShiftCounts := 0, nonDoitOps := [],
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
