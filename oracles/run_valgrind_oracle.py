#!/usr/bin/env python3
"""
Oracle 3 — Valgrind `ctgrind` Differential Meta-Oracle for `lean-bincheck` (Linux).

Cross-checks every corpus symbol between `lean-bincheck` (static all-path ELF audit)
and Valgrind Memcheck (`VALGRIND_MAKE_MEM_UNDEFINED` + `--error-exitcode=9`):
  - FAILS NON-ZERO if `lean-bincheck = CLEAN` AND `Valgrind = LEAK` (soundness bug!).
  - Confirms Valgrind itself catches `bc_mut_branch` (oracle liveness check).
  - Demonstrates why `lean-bincheck` strictly dominates Valgrind on DSE wipes and stack spills.
"""

import argparse
import json
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ORACLES = ROOT / "oracles"
BUILD = ORACLES / "build"
BINCHECK = ROOT / ".lake" / "build" / "bin" / "lean-bincheck"
MANIFEST = ORACLES / "corpus.secret.json"

VALGRIND_LEAK_CODE = 9


def run(cmd, check=True):
    return subprocess.run(cmd, check=check, text=True, capture_output=True)


def main() -> int:
    parser = argparse.ArgumentParser(description="Valgrind ctgrind differential meta-oracle")
    parser.add_argument(
        "--require-valgrind",
        action="store_true",
        help="Fail instead of skipping if valgrind or <valgrind/memcheck.h> is unavailable",
    )
    args = parser.parse_args()

    if not BINCHECK.exists():
        print(f"error: {BINCHECK} not found; run `lake build` first", file=sys.stderr)
        return 1

    valgrind_bin = shutil.which("valgrind")
    has_header = Path("/usr/include/valgrind/memcheck.h").exists()
    if not valgrind_bin or not has_header:
        msg = "Oracle 3 (Valgrind ctgrind) skipped: requires Linux with `valgrind` and `<valgrind/memcheck.h>`."
        if args.require_valgrind:
            print(f"FAIL: {msg}", file=sys.stderr)
            return 1
        print(msg)
        return 0

    BUILD.mkdir(parents=True, exist_ok=True)
    corpus_obj = BUILD / "corpus_vg.o"
    vg_bin = BUILD / "valgrind_oracle"
    audit_json = BUILD / "valgrind_audit.json"

    # 1. Compile corpus.c at -O3 and link valgrind_oracle
    run(["clang", "-O3", "-DCORPUS_NO_MAIN", "-c", str(ORACLES / "corpus.c"), "-o", str(corpus_obj)])
    run(["clang", "-O1", str(ORACLES / "valgrind_oracle.c"), str(corpus_obj), "-o", str(vg_bin)])

    # 2. Audit the exact Valgrind oracle binary with lean-bincheck
    audit_proc = run(
        [str(BINCHECK), "audit", "--manifest", str(MANIFEST), "--binary", str(vg_bin), "--json", str(audit_json)],
        check=False,
    )
    if audit_proc.returncode != 0:
        print(audit_proc.stdout)
        print(audit_proc.stderr, file=sys.stderr)
        print("FAIL: lean-bincheck audit failed on valgrind_oracle binary", file=sys.stderr)
        return 1

    audit_data = json.loads(audit_json.read_text())
    results = audit_data["results"]

    print(f"Oracle 3: Valgrind ctgrind Differential Oracle | isa={audit_data['isa']}")
    print("-" * 108)
    print(f"{'SYMBOL':22} {'BINCHECK':10} {'VALGRIND':10} {'STATUS':24} NOTES")
    print("-" * 108)

    failures = []
    vg_caught_branch = False

    for bc in results:
        sym = bc["symbol"]
        bc_clean = bc["clean"]
        bc_label = "CLEAN" if bc_clean else "FAIL"

        vg_proc = run(
            [valgrind_bin, f"--error-exitcode={VALGRIND_LEAK_CODE}", "--track-origins=yes", "--quiet", str(vg_bin), sym],
            check=False,
        )
        vg_leaked = vg_proc.returncode == VALGRIND_LEAK_CODE
        if vg_proc.returncode not in (0, VALGRIND_LEAK_CODE):
            failures.append(f"{sym}: unexpected valgrind exit code {vg_proc.returncode}: {vg_proc.stderr.strip()}")
            vg_label = f"ERR({vg_proc.returncode})"
        else:
            vg_label = "LEAK" if vg_leaked else "CLEAN"

        if sym == "bc_mut_branch" and vg_leaked:
            vg_caught_branch = True

        # CRITICAL DIFFERENTIAL SOUNDNESS INVARIANT:
        # lean-bincheck = CLEAN AND Valgrind = LEAK ==> LIFTER BUG!
        if bc_clean and vg_leaked:
            status = "LIFTER BUG (FALSE CLEAN)!"
            note = "lean-bincheck claimed CLEAN but Valgrind ctgrind detected a secret-dependent leak!"
            failures.append(f"{sym}: {note}")
        elif bc_clean and not vg_leaked:
            status = "AGREE (CLEAN)"
            note = "both lean-bincheck and Valgrind report clean"
        elif (not bc_clean) and vg_leaked:
            status = "AGREE (LEAK)"
            kinds = ",".join(bc["findingKinds"])
            note = f"both caught leak; lean-bincheck=[{kinds}]"
        else:
            status = "BINCHECK STRICTER"
            kinds = ",".join(bc["findingKinds"])
            note = f"lean-bincheck caught [{kinds}] (blind spot for Valgrind)"

        print(f"{sym:22} {bc_label:10} {vg_label:10} {status:24} {note}")

    if not vg_caught_branch:
        failures.append("bc_mut_branch was not caught by Valgrind (oracle liveness check failed)")

    print("-" * 108)
    if failures:
        print(f"Oracle 3 FAILED ({len(failures)} issue(s)):", file=sys.stderr)
        for f in failures:
            print(f"  - {f}", file=sys.stderr)
        return 1

    print("Oracle 3 PASSED: zero false-clean disagreements (lean-bincheck = CLEAN => Valgrind = CLEAN).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
