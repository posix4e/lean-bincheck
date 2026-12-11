# lean-bincheck

A static **constant-time and memory-residue linter for linked binaries**, written in Lean 4 (`v4.35.0`).

`lean-bincheck audit` first checks the binary header (refusing unlinked `.o` relocatable objects, static archives, and universal/fat Mach-O containers) and, for 64-bit Mach-O binaries, extracts the `__stubs` address-to-symbol table directly from `LC_SEGMENT_64` (`S_SYMBOL_STUBS`), `LC_SYMTAB`, and `LC_DYSYMTAB`. It then runs `objdump -d`, parses the **text** `objdump` prints (replacing Mach-O stub targets with their symbol-table names instead of `objdump`'s offset labels), and runs an abstract taint analysis over each function named in a hand-written `.secret.json` manifest. It reports secret-dependent branches, secret-dependent addresses, variable-time opcodes on secrets (Intel DOIT / ARMv8.4 DIT allowlists), secret stack residue and missing heap wipes.

What it is **not**:

- It is **not a lift of machine code into Lean**. No instruction bytes are decoded here; the disassembler is trusted, and the "semantics" is a hand-written transfer function over mnemonics and operand strings.
- It has **no soundness proof**. Earlier revisions shipped non-interference theorems; they were stated against a model defined from the analyzer's own abstract state and said nothing about real machine code, so they were removed (see `LeanBinCheck/Audit.lean`, Section 4, for what a real statement would need). The only Lean-checked facts left are `decide`/`simp` facts about the opcode allowlists in `Doit.lean`, and a build-time gate (`Gate.lean`) that rejects `sorry`, extra axioms, `unsafe`/`partial`, `@[extern]` and `@[implemented_by]` in the library.
- A `CLEAN` verdict therefore means "this linter found nothing under the assumptions below", not "this function is constant-time".

The evidence that the linter behaves is the built-in self-test and the differential oracles under `oracles/`.

## What `audit` checks

For every manifest symbol, a bounded fixed-point abstract interpretation over reachable direct-branch paths in the function's disassembly (emitting `no-fixpoint` if it does not converge and skipping instructions unreachable from entry), with abstract values `pub | pubZero | sec | objPtr id off | objAny id | spOff off | glob`:

| Finding kind | Meaning |
|---|---|
| `secret-branch` | conditional branch on secret flags / register |
| `secret-indirect-branch` | indirect `jmp`/`call` through a secret register or memory cell |
| `secret-addr` | memory operand whose base or index is secret |
| `secret-shift-count` | variable-count shift/rotate (`%cl`, `shlx`/`shrx`/`sarx`, `lsl`/`lsr`/`asr`/`ror` register forms, `lslv`/`lsrv`/`asrv`/`rorv`) whose count operand is secret |
| `non-doit` | instruction outside the DOIT / DIT scalar allowlist (division, `lock`/atomics, SSE/AVX/NEON, non-DOIT BMI/sign-extend, ...) with a secret operand |
| `untracked-secret-store` | secret stored through a pointer that is neither an exact stack slot nor a manifest object |
| `unwiped-stack-spill` | stack bytes that may hold a secret at `ret` / tail call |
| `missing-wipe` | fewer explicit scalar zero-stores into a manifest object before `free` / return than `expectWipeBytes` |
| `assert-call`, `outlined-call` | call to an assert/abort/panic target or a compiler-outlined helper |
| `unparsed-line` | a line inside the symbol that is not an instruction (or the symbol is empty) |
| `unmodelled-instruction` | an instruction, operand shape, indirect jump or fall-through off the end of the symbol that the transfer function has no model for |
| `no-fixpoint` | the fixed-point iteration did not converge within its round budget |
| `symbol-not-found` | the manifest symbol is not in the disassembly |

The analysis is meant to **fail closed**: when it does not know something, the value becomes secret or the symbol fails. In particular:

- a load through any pointer that is not a tracked stack slot, a manifest object or global data is **secret**;
- a public store clears a secret stack range only if it overwrites all of it; a load that overlaps a secret range at any offset is secret; an 8/16-bit register write keeps the rest of the old value;
- pointer arithmetic with a non-constant (`add`/`sub` of a register, `lea` with an index, a join of two offsets) gives "pointer into object `id` at an unknown offset" (`objAny`): loads through it are secret and zero stores through it do not count as wiped bytes;
- after a call, the return register is **secret** unless the callee is on the allocator/deallocator allowlist; all other caller-saved integer and vector registers and the flags are secret; if the callee could see a pointer into the frame, every later stack load is secret; bytes wiped so far stop counting unless the callee is on the allowlist;
- `adc`/`sbb`/`rcl`/`rcr` and `cmov`/`set` pick up taint from the flags.

## Assumptions (not checked)

1. **The manifest is the contract.** `.secret.json` is hand-written and nothing checks it against the source. A register that is not listed in `secretRegs` or `objShapes` is **public at entry** and is assumed not to point at anything secret that the function will then treat as public; arguments passed on the stack are public. A wrong or incomplete manifest gives a wrong verdict.
2. **Whole-object taint, no bounds check.** Every byte reachable through an `objShapes` pointer is treated as secret, at any offset; there is no bounds check. `objShapes` entries carry only `reg` (unused fields such as `sizeBytes` or `secretOffsets` are refused by the parser rather than silently ignored).
3. **Allocator allowlist.** Calls to `malloc`, `calloc`, `realloc`, `aligned_alloc`, `memalign`, `valloc`, `pvalloc`, `posix_memalign`, the `mi_*alloc*` family and `lean_alloc_*` return a public pointer; `free`, `__wrap_free`, `mi_free`, `lean_free_object`, `lean_free_small`, `lean_free_small_object`, `lean_dealloc` are deallocators (`isAllocTarget` / `isFreeTarget` in `Audit.lean`). Matching is by symbol name as printed by `objdump`, except Mach-O symbol-stub targets (`S_SYMBOL_STUBS`), which are resolved directly from the binary's `LC_SYMTAB` / `LC_DYSYMTAB` indirect symbol table (unresolved stub entries fail closed as `<unresolved-stub>`).
4. **Global data is public.** Anything addressed rip-relative, absolutely or segment-relative (and anything reached through such an address with a public index) is public when loaded. A callee that stashes a secret in a global and a caller that reads it back are not connected. Storing a secret to a global is reported.
5. **Callees follow the ABI.** Callee-saved registers and the stack pointer survive a call, and a callee writes into the caller's frame only through a pointer it was given.
6. **The disassembler is right.** Instruction boundaries, mnemonics, operands and symbol extents are taken from `objdump`'s text. Only code reachable from the symbol's first instruction through direct branches is analysed (an indirect jump fails the symbol).
7. **The vendor allowlists and runtime mode.** `doitX86Allowlist` matches Intel's published DOIT Table 1 (`2026-02-23`, Document ID `768547`, saved in `data/intel-doit-2026-02-23.txt`) and `ditArm64Allowlist` matches Arm's A64 ISA XML `PSTATE.DIT` list (`2026-09`, saved in `data/arm-a64-dit-2026-09.txt`), verified in both `self-test` and `oracles/verify_vendor_lists.py` with structural/non-data-operand instructions separated into `structuralX86Allowlist`/`structuralArm64Allowlist`. DOITM / `PSTATE.DIT` must still be enabled at run time, and speculative execution is not modelled.
8. **Operand widths** come from AT&T suffixes and register names; where the width is unknown, loads and secret stores assume 64 bytes and public stores clear nothing.

Known sources of false `FAIL`s (by design): vectorised code touching secrets, `rep stos`-style wipes, wipes through a loop pointer, stack realignment (`and $-16,%rsp`), jump tables, reloading a spilled object pointer.

## What is and is not tested

- **In CI — x86-64 Linux ELF (`.github/workflows/ci.yml`, `ubuntu-latest`):** `lake build`, `lean-bincheck self-test`, `oracles/verify_vendor_lists.py`, audits of `clang -O3 oracles/corpus.c` linked with `oracles/cx.s`, `oracles/shifts.c` (public vs secret shift counts), and `oracles/stubs.c`, refusal of unlinked ELF `.o` (`ET_REL`), Oracle 1 (sentinel) and Oracle 3 (Valgrind).
- **In CI — ARM64 macOS Mach-O (`.github/workflows/ci.yml`, `macos-15`):** `lake build`, `lean-bincheck self-test`, `oracles/verify_vendor_lists.py`, audits of `clang -O3 oracles/corpus.c` (linked Mach-O executable and `.dylib`), `oracles/shifts.c`, and `oracles/stubs.c` (non-tail `bl` calls through `__TEXT,__stubs` to `_free`, `_malloc` and `_abort`), refusal of unlinked Mach-O `.o` (`MH_OBJECT`), and Oracle 1 (sentinel).
- **Refused containers:** unlinked object files (`MH_OBJECT` / `ET_REL`), static archives (`.a`), and universal/fat Mach-O binaries (extract a single slice with `lipo -thin <arch>` first) are refused fail-closed before disassembly.
- **Not in CI:** `oracles/cx.s` is x86-64 only, Oracle 3 (Valgrind) is Linux only, and Oracle 2 (`oracles/run_dudect_oracle.py`) is not run in CI.
- **`tier`:** the manifest's `tier` field (`fast` / `equivalence`) is only a label that is echoed in the report. There is no equivalence checking.

## Oracles (`oracles/`)

These test `lean-bincheck` itself against compiled code:

1. **Oracle 1 — Runtime Stack & Heap Sentinel Canary Probe (`oracles/sentinel_probe.c`, `oracles/run_sentinel_oracle.py`):**
   Written for macOS ARM64 and Linux x86-64; CI runs it on both Linux x86-64 and macOS ARM64. Injects known 64-bit secret sentinels (`0xA55A5AA5DEADBEEF`), inspects heap bytes right at `free()` time (before allocator zeroing) and scans the popped stack frame after `ret`, cross-checking against `lean-bincheck` on the exact same linked binary. Fails non-zero if `lean-bincheck = CLEAN` ever disagrees with surviving sentinel bytes.
2. **Oracle 2 — Per-CPU-Stepping `dudect` Silicon Harness (`oracles/dudect_oracle.c`, `oracles/run_dudect_oracle.py`):**
   **Not run in CI.** Written for Apple Silicon (`cntvct_el0` + `isb`, enabling and verifying `PSTATE.DIT` via `msr dit, #1` / `mrs`) and x86-64 (`rdtscp` + `lfence`). Measures the corpus kernels on the machine it runs on and checks that leaky mutations (`bc_mut_branch`, `bc_mut_div`) trip Welch's `|t| >= 4.5`. A timing test on one machine certifies nothing about other CPUs.
3. **Oracle 3 — Valgrind `ctgrind` Differential Oracle (`oracles/valgrind_oracle.c`, `oracles/run_valgrind_oracle.py`):**
   Runs on Linux CI (`VALGRIND_MAKE_MEM_UNDEFINED` + `--error-exitcode=9`). Cross-checks every corpus symbol against `lean-bincheck` and fails if `lean-bincheck = CLEAN` ∧ `Valgrind = LEAK` (an analyzer bug). On x86-64 it also links `oracles/cx.s` (manifest `oracles/cx.secret.json`): six small assembly functions that branch on a secret through a narrow store, a call result, pointer arithmetic and an untracked pointer. For each of them Valgrind must report a leak and `lean-bincheck` must report `FAIL`. Valgrind only sees the paths the harness executes, so agreement here is a regression test, not a proof.

## Lean 4 Modules

| Module | Role |
|---|---|
| `LeanBinCheck/Manifest.lean` | JSON parser & serializer for `.secret.json` (`Isa`, `Tier`, `ObjShape`, `SymbolSpec`, `SecretManifest`), `arg0`..`arg7` and sub-/vector-register normalization. |
| `LeanBinCheck/Doit.lean` | Strictly vendor-verified Intel DOIT (`2026-02-23`, Doc ID `768547`, `isDoitSafeX86`) and Arm A64 `PSTATE.DIT` (`2026-09`, `isDitSafeArm64`) scalar allowlists, separated structural/non-data-operand allowlists (`isStructuralOp`), pure drift verifiers against `data/intel-doit-2026-02-23.txt` and `data/arm-a64-dit-2026-09.txt`, hazard classifiers (`isDivOp`, `isSimdOp`, `isAtomicOp`, `isBranchOp`, `isCallOp`, `isRetOp`, `isZeroStore`), and kernel-checked `decide`/`simp` facts about those lists. |
| `LeanBinCheck/Binary.lean` | Pure, total linked-binary container validator (`inspectBinary`, refusing `MH_OBJECT`, `ET_REL`, static archives and universal/fat Mach-O binaries) and 64-bit Mach-O `S_SYMBOL_STUBS` symbol-table resolver (`LC_SEGMENT_64` + `LC_SYMTAB` + `LC_DYSYMTAB`). |
| `LeanBinCheck/Audit.lean` | IR (`Operand`, `Instr`, `FnIR`), `objdump -d` / `llvm-objdump -d` text parser, Mach-O stub label rewriter (`resolveFnStubs`), the abstract taint/residue analyzer (`auditFn`), and a comment stating that there is no soundness theorem. |
| `LeanBinCheck/Gate.lean` | Build-time hygiene gate (`#assert_axioms`, `#assert_all_axioms LeanBinCheck`) rejecting `sorryAx`, extra axioms, `unsafe`/`partial`, `@[extern]` and `@[implemented_by]` in `Manifest`, `Doit`, `Binary` and `Audit`. It is not a correctness statement about the analyzer. |
| `LeanBinCheck/Main.lean` | `lean-bincheck` CLI (`self-test` and `audit`). |

## Quick Start

### Build and Run Static Self-Test

```bash
lake build
./.lake/build/bin/lean-bincheck self-test
```

### Audit a Real `-O3` Compiled Binary

```bash
mkdir -p oracles/build
clang -O3 oracles/corpus.c -o oracles/build/corpus               # arm64 Mach-O or x86-64 ELF
./.lake/build/bin/lean-bincheck audit \
  --manifest oracles/corpus.secret.json \
  --binary oracles/build/corpus
clang -O3 oracles/stubs.c -o oracles/build/stubs                 # non-tail stub calls (_free/_malloc/_abort)
./.lake/build/bin/lean-bincheck audit \
  --manifest oracles/stubs.secret.json \
  --binary oracles/build/stubs
clang -O3 oracles/shifts.c -o oracles/build/shifts               # public vs secret shift counts (add -mbmi2 on x86-64)
./.lake/build/bin/lean-bincheck audit \
  --manifest oracles/shifts.secret.json \
  --binary oracles/build/shifts
# On x86-64, also link and audit the hand-written counterexamples:
clang -O3 oracles/corpus.c oracles/cx.s -o oracles/build/corpus
./.lake/build/bin/lean-bincheck audit \
  --manifest oracles/cx.secret.json \
  --binary oracles/build/corpus
```

The corpus manifest expects 3 `CLEAN` kernels and 5 caught mutations; the stubs manifest expects 2 `CLEAN` non-tail stub callers and 2 caught stub mutations; the shifts manifest expects 2 `CLEAN` public/immediate shifts and 4 caught secret-count shifts; the `cx` manifest expects all six counterexamples to `FAIL`. Unlinked `.o` object files are refused fail-closed (`MH_OBJECT` / `ET_REL`). The command exits non-zero if a symbol marked `"expectClean": false` is reported `CLEAN`.

Optional flags:
- `--isa auto|x86_64|arm64` — override ISA detection from binary/`objdump` headers.
- `--json <path>` — emit structured per-symbol JSON audit report.
- `--strict` — fail on any non-clean symbol regardless of `expectClean` negative-control markers.

### Run the Oracles

```bash
# Oracle 1: Stack & Heap Sentinel Canary Probe (in CI on Linux x86-64 and macOS arm64)
python3 oracles/run_sentinel_oracle.py

# Oracle 2: dudect timing oracle (not in CI)
python3 oracles/run_dudect_oracle.py

# Oracle 3: Valgrind ctgrind Differential Oracle (in CI; Linux only, skipped elsewhere
# unless --require-valgrind is given)
python3 oracles/run_valgrind_oracle.py --require-valgrind
```

## `.secret.json` Manifest Format

Written by hand, per binary. `secretRegs` are registers holding a secret value at entry; `objShapes` are registers holding a pointer to a secret object (each entry carries only `reg`; unsupported fields like `sizeBytes` or `secretOffsets` are rejected so manifests cannot imply unchecked offset or bounds filtering); `pubRegs` is documentation only, because every register not listed elsewhere is already public; `tier` is a report label only. `expectWipeBytes` is the number of distinct object bytes that must be explicitly zero-stored at every `free` / return. `expectClean: false` with `expectedKinds` marks a negative control.

```json
{
  "isa": "auto",
  "symbols": [
    {
      "symbol": "bc_wipe_explicit",
      "secretRegs": [],
      "pubRegs": [],
      "objShapes": [
        { "reg": "arg0" }
      ],
      "expectWipeBytes": 32,
      "tier": "fast"
    }
  ]
}
```
