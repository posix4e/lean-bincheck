# lean-bincheck

Standalone post-link **`Lean → C → Asm → Lean`** binary secrecy and memory-residue verification tool written in Lean 4 (`v4.35.0`), with audited **Intel DOIT (x86-64)** and **ARMv8.4 FEAT_DIT (ARM64)** opcode allowlists, `.secret.json` manifest support, kernel-checked non-interference and stack-residue soundness proofs (`#assert_all_axioms`), and a **3-oracle meta-verification suite** that tests `lean-bincheck` itself.

## Architecture: Two-Tier App Gate vs. Three-Oracle Tool Self-Verification

`lean-bincheck` separates **what application repositories run in CI** from **what validates the binary verifier itself**:

### 1. Application CI: Two-Tier Static Post-Link Gate (Zero Per-App Valgrind / `dudect`)

Applications declare their secret-handling symbols in a `.secret.json` manifest and run `lean-bincheck audit` on the final post-link binary (macOS/iOS ARM64 Mach-O or Linux x86-64 ELF):

| Tier | When it runs | What it enforces |
|---|---|---|
| **Tier 1 (`fast`)** | Every PR (seconds, deterministic) | All-path fixed-point abstract taint and residue analysis over post-link disassembly: zero secret-dependent conditional branches (`secretBranches`), zero secret-dependent memory addresses (`secretAddrs`), strict **Intel DOIT / ARMv8.4 DIT** scalar opcode allowlist on every `.sec` operand (`nonDoitOps` — rejecting `div`/`idiv`/`udiv`/`sdiv`, `lock`/atomics, and SSE/AVX/NEON vector ops), zero unwiped `sp`/`rsp` secret stack spills at `ret` (`unwipedSecretSlotsAtRet`), explicit scalar heap zero-stores before `free()` (`zeroStoresBeforeFree >= expectWipeBytes`, catching Clang `-O3` DSE-deleted `memset`), and zero non-`NDEBUG` assert calls or compiler-outlined helpers (`assertCalls`, `outlinedCalls`). |
| **Tier 2 (`equivalence`)** | Opt-in / release crypto kernels | Machine-checked post-link functional + constant-time binary equivalence proofs against the Lean specification. |

Why applications do not need per-app Valgrind or `dudect`:
- All-path static lifting works identically on macOS/iOS ARM64 Mach-O and Linux x86-64 ELF (Valgrind does not exist on iOS/macOS ARM64).
- All-path analysis covers rare carry/edge paths (e.g. `2^-224` carry boundaries) that dynamic test inputs never exercise.
- Static spill and zero-store tracking catches unwiped stack frames and Clang `-O3` Dead Store Elimination (DSE) deleting `memset` before `free()` — both invisible to Valgrind Memcheck.

### 2. Tool Self-Verification: Three Independent Meta-Oracles (`oracles/`)

Valgrind `ctgrind`, per-CPU-stepping `dudect`, and runtime stack/heap sentinel probes live one level up inside `oracles/`, testing **`lean-bincheck` itself** against a real `-O3` compiled C corpus (`oracles/corpus.c`):

1. **Oracle 1 — Runtime Stack & Heap Sentinel Canary Probe (`oracles/sentinel_probe.c`, `oracles/run_sentinel_oracle.py`):**
   Runs natively on macOS ARM64 and Linux x86-64. Injects known 64-bit secret sentinels (`0xA55A5AA5DEADBEEF`), inspects heap bytes right at `free()` time (before allocator zeroing) and scans the popped stack frame after `ret`, cross-checking against `lean-bincheck` on the exact same linked binary. Fails non-zero if `lean-bincheck = CLEAN` ever disagrees with surviving sentinel bytes.
2. **Oracle 2 — Per-CPU-Stepping `dudect` Silicon Harness (`oracles/dudect_oracle.c`, `oracles/run_dudect_oracle.py`):**
   Runs natively on Apple Silicon (`cntvct_el0` + `isb`, enabling and verifying `PSTATE.DIT` via `msr dit, #1` / `mrs`) and x86-64 (`rdtscp` + `lfence`). Certifies the DOIT/DIT allowlist on real silicon per CPU stepping (catching hardware-only residuals such as hypervisor-dropped `DOITM`/`PSTATE.DIT`, DMP/GoFetch, or Hertzbleed) and confirms leaky mutations (`bc_mut_branch`, `bc_mut_div`) trip Welch's `|t| >= 4.5`.
3. **Oracle 3 — Valgrind `ctgrind` Differential Oracle (`oracles/valgrind_oracle.c`, `oracles/run_valgrind_oracle.py`):**
   Runs on Linux CI (`VALGRIND_MAKE_MEM_UNDEFINED` + `--error-exitcode=9`). Cross-checks every corpus symbol against `lean-bincheck` and fails CI immediately if `lean-bincheck = CLEAN` ∧ `Valgrind = LEAK` (indicating a lifter/analyzer soundness bug), while confirming `lean-bincheck` catches DSE wipes and stack spills that Valgrind misses.

## Lean 4 Core Modules

| Module | Role |
|---|---|
| `LeanBinCheck/Manifest.lean` | Pure total JSON parser & serializer for `.secret.json` (`Isa`, `Tier`, `ObjShape`, `SymbolSpec`, `SecretManifest`) with portable `arg0`..`arg7` and ISA register normalization. |
| `LeanBinCheck/Doit.lean` | Audited Intel x86-64 DOIT (`isDoitSafeX86`) and ARMv8.4 DIT (`isDitSafeArm64`) allowlists, hazard classifiers (`isDivOp`, `isSimdOp`, `isAtomicOp`, `isBranchOp`, `isCallOp`, `isRetOp`, `isZeroStore`), and kernel-checked theorems (`doitX86_rejects_div_lock_simd`, `ditArm64_rejects_udiv_atomic_neon`, `doitX86_implies_not_div_atomic_simd`, `ditArm64_implies_not_div_atomic_simd`). |
| `LeanBinCheck/Audit.lean` | Multi-ISA IR (`Operand`, `Instr`, `FnIR`), `objdump -d` / `llvm-objdump -d` parser (macOS ARM64 Mach-O + Linux x86-64 ELF), all-path fixed-point abstract taint/residue analyzer (`auditFn`), operational semantics, and proved soundness theorems (`step_noninterference`, `ret_residue_independent`, `audit_clean_noninterference`). |
| `LeanBinCheck/Gate.lean` | Compile-time axiom & hygiene gate (`#assert_axioms` and `#assert_all_axioms LeanBinCheck`) rejecting `sorryAx`, extra axioms, `unsafe`/`partial`, `@[extern]`, and `@[implemented_by]` across all declarations in `Manifest`, `Doit`, and `Audit`. |
| `LeanBinCheck/Main.lean` | `lean-bincheck` CLI (`self-test` and `audit`). |

## Quick Start

### Build and Run Static Self-Test

```bash
lake build
./.lake/build/bin/lean-bincheck self-test
```

### Audit a Real `-O3` Compiled Binary

```bash
clang -O3 oracles/corpus.c -o oracles/corpus
./.lake/build/bin/lean-bincheck audit \
  --manifest oracles/corpus.secret.json \
  --binary oracles/corpus
```

Optional flags:
- `--isa auto|x86_64|arm64` — override ISA detection from `objdump` headers.
- `--json <path>` — emit structured per-symbol JSON audit report.
- `--strict` — fail on any non-clean symbol regardless of `expectClean` negative-control markers.

### Run the 3-Oracle Self-Verification Suite

```bash
# Oracle 1: Stack & Heap Sentinel Canary Probe (macOS ARM64 & Linux x86-64)
python3 oracles/run_sentinel_oracle.py

# Oracle 2: Per-CPU-Stepping dudect Silicon Timing Oracle (Apple Silicon & x86-64)
python3 oracles/run_dudect_oracle.py

# Oracle 3: Valgrind ctgrind Differential Oracle (Linux; skipped cleanly on macOS)
python3 oracles/run_valgrind_oracle.py
```

## `.secret.json` Manifest Format

```json
{
  "isa": "auto",
  "symbols": [
    {
      "symbol": "bc_wipe_explicit",
      "secretRegs": [],
      "pubRegs": [],
      "objShapes": [
        { "reg": "arg0", "sizeBytes": 32, "secretOffsets": [0, 8, 16, 24] }
      ],
      "expectWipeBytes": 32,
      "tier": "fast"
    }
  ]
}
```
