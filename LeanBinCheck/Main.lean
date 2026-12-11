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
