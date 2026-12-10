#!/usr/bin/env python3
"""
Oracle 2 — Per-CPU-Stepping `dudect` Silicon Timing Meta-Oracle for `lean-bincheck`.

Certifies the Intel DOIT / ARMv8.4 DIT opcode allowlist on real host silicon:
1. Compiles `corpus.c` at `-O3` and links `dudect_oracle` (enabling PSTATE.DIT on ARM64).
2. Audits THAT EXACT binary with `lean-bincheck`.
3. Runs Welch's |t| across `bc_ct_eq`, `bc_ct_select`, `bc_mut_branch`, and `bc_mut_div`.
4. Fails non-zero if ANY `lean-bincheck = CLEAN` kernel leaks timing on real silicon
   (|t| >= 4.5 across confirmation) or if the leaky controls fail to trip!
"""

import json
import platform
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ORACLES = ROOT / "oracles"
BUILD = ORACLES / "build"
BINCHECK = ROOT / ".lake" / "build" / "bin" / "lean-bincheck"
MANIFEST = ORACLES / "corpus.secret.json"


def run(cmd, check=True):
    return subprocess.run(cmd, check=check, text=True, capture_output=True)


def main() -> int:
    if not BINCHECK.exists():
        print(f"error: {BINCHECK} not found; run `lake build` first", file=sys.stderr)
        return 1

    BUILD.mkdir(parents=True, exist_ok=True)
    corpus_obj = BUILD / "corpus_dudect.o"
    dudect_bin = BUILD / "dudect_oracle"
    audit_json = BUILD / "dudect_audit.json"

    # 1. Compile corpus.c at -O3
    run(["clang", "-O3", "-DCORPUS_NO_MAIN", "-c", str(ORACLES / "corpus.c"), "-o", str(corpus_obj)])

    # 2. Compile and link dudect_oracle (with ARMv8.4-A DIT instructions on arm64/aarch64)
    arch = platform.machine().lower()
    link_cmd = ["clang", "-O2"]
    if arch in ("arm64", "aarch64"):
        link_cmd.append("-march=armv8.4-a")
    link_cmd += [str(ORACLES / "dudect_oracle.c"), str(corpus_obj), "-lm", "-o", str(dudect_bin)]
    run(link_cmd)

    # 3. Audit the exact dudect binary with lean-bincheck
    audit_proc = run(
        [str(BINCHECK), "audit", "--manifest", str(MANIFEST), "--binary", str(dudect_bin), "--json", str(audit_json)],
        check=False,
    )
    if audit_proc.returncode != 0:
        print(audit_proc.stdout)
        print(audit_proc.stderr, file=sys.stderr)
        print("FAIL: lean-bincheck audit failed on dudect_oracle binary", file=sys.stderr)
        return 1

    audit_data = json.loads(audit_json.read_text())
    audit_by_sym = {r["symbol"]: r for r in audit_data["results"]}

    # 4. Run dudect on live silicon (re-verify once only if a CLEAN kernel hits transient OS jitter)
    dudect_data = json.loads(run([str(dudect_bin)]).stdout)
    clean_spiked = any(
        audit_by_sym.get(e["symbol"], {}).get("clean", False) and e["leak_detected"]
        for e in dudect_data["results"]
    )
    if clean_spiked:
        dudect_data = json.loads(run([str(dudect_bin)]).stdout)

    print(
        f"Oracle 2: Per-Stepping dudect Silicon Oracle | isa={dudect_data['isa']} | "
        f"cpu={dudect_data['cpu_stepping']} | timer={dudect_data['timer']} | "
        f"PSTATE.DIT={dudect_data['dit_enabled']}"
    )
    print("-" * 112)
    print(f"{'SYMBOL':20} {'BINCHECK':10} {'MEAN0':10} {'MEAN1':10} {'|t|':10} {'SILICON':10} {'STATUS':20} NOTES")
    print("-" * 112)

    failures = []
    if dudect_data["isa"] == "arm64" and not dudect_data["dit_enabled"]:
        failures.append("ARM64 PSTATE.DIT failed to latch (msr dit, #1 not preserved by CPU/hypervisor!)")

    leaky_tripped = False
    for entry in dudect_data["results"]:
        sym = entry["symbol"]
        m0 = entry["mean0"]
        m1 = entry["mean1"]
        abs_t = entry["abs_t"]
        leaked = entry["leak_detected"]

        bc = audit_by_sym[sym]
        bc_clean = bc["clean"]
        bc_label = "CLEAN" if bc_clean else "FAIL"
        si_label = "LEAK" if leaked else "BOUNDED"

        if bc_clean and leaked:
            status = "ALLOWLIST BUG!"
            note = f"lean-bincheck claimed CLEAN but silicon measured |t|={abs_t:.2f} >= {dudect_data['threshold']}"
            failures.append(f"{sym}: {note}")
        elif bc_clean and not leaked:
            status = "AGREE (CLEAN)"
            note = f"|t|={abs_t:.2f} < {dudect_data['threshold']} (DOIT/DIT certified on stepping)"
        elif (not bc_clean) and leaked:
            leaky_tripped = True
            status = "AGREE (LEAK)"
            kinds = ",".join(bc["findingKinds"])
            note = f"silicon |t|={abs_t:.2f} >= {dudect_data['threshold']}; lean-bincheck caught [{kinds}]"
        else:
            status = "STATIC STRICTER"
            kinds = ",".join(bc["findingKinds"])
            note = f"caught statically [{kinds}] even though stepping showed |t|={abs_t:.2f}"

        print(
            f"{sym:20} {bc_label:10} {m0:10.2f} {m1:10.2f} {abs_t:10.2f} {si_label:10} {status:20} {note}"
        )

    if not leaky_tripped:
        failures.append("neither bc_mut_branch nor bc_mut_div tripped |t| >= 4.5 (timing rig sensitivity check failed)")

    print("-" * 112)
    if failures:
        print(f"Oracle 2 FAILED ({len(failures)} issue(s)):", file=sys.stderr)
        for f in failures:
            print(f"  - {f}", file=sys.stderr)
        return 1

    print("Oracle 2 PASSED: all lean-bincheck CLEAN kernels are timing-bounded on silicon and leaky controls tripped.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
