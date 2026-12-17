"""Check the full Lean source and write a record only after all checks succeed.

Run from the workspace root. With a separate Mathlib checkout, pass its path
as the only argument; the pinned checkout must already be built or cached.
"""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SOURCE = HERE / "NilpotentRates.lean"
REVISION = "79e94a093aff4a60fb1b1f92d9681e407124c2ca"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check(condition, reason):
    if not condition:
        raise SystemExit(reason)


def main():
    if len(sys.argv) == 2:
        mathlib = Path(sys.argv[1]).resolve()
        lean = ["lake", "env", "lean"]
        source_arg = str(SOURCE)
        cwd = mathlib
    else:
        check(len(sys.argv) == 1, "Expected at most one Mathlib path")
        mathlib = ROOT / ".tooling/as-formal/mathlib"
        lean = ["python", "-B", "-X", "utf8", ".tooling/as-formal/run.py", "lean"]
        source_arg = "../../../operator-powers/NilpotentRates.lean"
        cwd = ROOT
    revision = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=mathlib, text=True).strip()
    check(revision == REVISION, f"Unexpected Mathlib revision: {revision}")
    changes = subprocess.check_output(
        ["git", "status", "--porcelain", "--", "Mathlib", "Mathlib.lean",
         "lean-toolchain", "lake-manifest.json"], cwd=mathlib, text=True)
    check(not changes, "Local modifications in the pinned Mathlib tree")
    version = subprocess.check_output(
        [*lean, "--version"], cwd=cwd, encoding="utf8").strip()
    check("version 4.22.0," in version, version)
    data = SOURCE.read_bytes()
    source = data.decode("utf8")
    # Supplement the actual dependency check with a conservative source scan.
    forbidden = re.findall(
        r"\b(?:sorry|sorryAx|admit|axiom|unsafe|implemented_by|"
        r"native_decide|ofReduceBool|extern|run_tac|run_cmd|set_option|opaque|"
        r"variable|variables|assume|constant|postulate)\b", source)
    check(not forbidden, f"Review source tokens: {forbidden}")
    public = re.findall(r"^theorem (\w+)", source, re.M)
    requested = re.findall(r"^#print axioms (\w+)$", source, re.M)
    check(sorted(public) == sorted(requested), "Audit must cover every public theorem")
    check({"problem_one", "original_order_bound", "main_result",
           "distance_root_limit", "growing_orders"} <= set(public), "Missing conclusion")
    cmd = [*lean, "-DwarningAsError=true", source_arg]
    result = subprocess.run(cmd, cwd=cwd, capture_output=True, encoding="utf8")
    print(result.stdout, end="")
    print(result.stderr, file=sys.stderr, end="")
    check(result.returncode == 0, f"Lean returned {result.returncode}")
    check(data == SOURCE.read_bytes(), "Source changed during checking")
    check("sorryAx" not in result.stdout + result.stderr, "Placeholder in dependency graph")
    rows = re.findall(r"'NilpotentRates\.(\w+)' depends on axioms: \[([^\]]*)\]", result.stdout)
    check([name for name, _ in rows] == requested, "Incomplete or reordered axiom reports")
    for name, axioms in rows:
        check(set(axioms.split(", ")) <= ALLOWED, f"{name}: {axioms}")
    record = dict(
        command=cmd, workingDirectory="pinned Mathlib checkout" if cwd == mathlib else "workspace root",
        version=version, mathlibRevision=revision, sourceSHA256=hashlib.sha256(data).hexdigest(),
        exitCode=result.returncode,
        portableCommand="lake env lean -DwarningAsError=true /absolute/path/to/operator-powers/NilpotentRates.lean",
        checkedDeclarations=requested, allowedAxioms=sorted(ALLOWED),
        stdout=result.stdout, stderr=result.stderr,
        scope="The single reciprocal shift on complex l2: Hilbert setting, coordinates, "
              "nilpotent norm approximation, compactness, spectrum {0}, non-nilpotence, "
              "two-sided distance estimates, root limit 1, liminf >= 1 for growing orders, "
              "and >= 1/24 for arbitrary positive annihilating exponents, including the "
              "least orders. Problem 1 is negated directly. No general weights or envelope test.")
    (HERE / "nilpotent-rates-lean.json").write_text(
        json.dumps(record, indent=2, ensure_ascii=False) + "\n", encoding="utf8")
    print(f"Verified {len(rows)} public theorems. SHA-256: {record['sourceSHA256']}")


if __name__ == "__main__":
    main()
