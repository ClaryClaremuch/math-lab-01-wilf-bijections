"""Rebuild the listed proofs in a fresh directory with an isolated Lean path."""
from __future__ import annotations

from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import os
import shutil
import subprocess
import sys

MODULES = (
    "Series", "Normalize", "Combinators", "Agreement", "Walk", "State",
    "Front", "Segments",
    "Order", "Gaps", "Run", "Interior", "Plain", "Cuts", "Slots", "Real",
    "Transitions", "Simulation",
    "PatternAvoidance", "PermutationInsert", "FormalTarget", "InsertionStats",
    "GapListBridge", "TracePointwise", "Words", "Trail", "Statistics", "Counts",
    "FiniteFibers", "ListFiberIndex", "ParentUniqueBirch", "DeleteMax", "Reconstruct",
    "Enumeration", "Bijections", "Distributions", "Result",
)
HERE = Path(__file__).resolve().parent
VERSION = "4.26.0"
COMMIT = "d8204c9fd894f91bbb2cdfec5912ec8196fd8562"
FINAL = ("Wilf.treeRefinement", "Wilf.restrictedForestBijection", "Wilf.avoidanceExtension",
         "Wilf.preservingBijection", "Wilf.baseline", "Wilf.jointExtension",
         "Wilf.distributions", "Wilf.result")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean 4.26.0 executable")
    args = parser.parse_args()
    lean = Path(args.lean).resolve() if Path(args.lean).is_file() else args.lean
    version = subprocess.check_output([lean, "--version"], encoding="utf-8").strip()
    print(version, flush=True)
    if f"version {VERSION}," not in version or COMMIT not in version:
        raise SystemExit("The recorded toolchain is required.")
    with TemporaryDirectory(prefix="verify-wilf-") as folder:
        root = Path(folder)
        (root / "lean-toolchain").write_bytes(f"leanprover/lean4:v{VERSION}\n".encode("ascii"))
        env = dict(os.environ, LEAN_PATH=str(root))
        checked = set()
        for name in MODULES:
            source = HERE / (name + ".lean")
            shutil.copyfile(source, root / source.name)
            print(source.name, sha256(source.read_bytes()).hexdigest(), flush=True)
            cmd = [lean, "-DwarningAsError=true", "-DmaxHeartbeats=1500000",
                   "-o", name + ".olean", source.name]
            run = subprocess.run(cmd, cwd=root, env=env, encoding="utf-8",
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if run.stdout:
                print(run.stdout, end="", flush=True)
            run.check_returncode()
            if "sorryAx" in run.stdout:
                raise SystemExit("Unexpected sorryAx dependency.")
            for line in run.stdout.splitlines():
                name0, sep, report = line.partition("' depends on axioms: [")
                if not sep or name0[1:] not in FINAL:
                    continue
                if not report.endswith("]") or set(report[:-1].split(", ")) != AXIOMS:
                    raise SystemExit(f"Unexpected axiom report for {name0[1:]}")
                checked.add(name0[1:])
        if checked != set(FINAL):
            raise SystemExit(f"Missing final axiom reports for {set(FINAL) - checked}")
    print(f"Verified {len(MODULES)} modules and {len(checked)} final axiom reports.")
    print("All listed modules checked in a clean build.", flush=True)


if __name__ == "__main__":
    main()
