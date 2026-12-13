"""Shared Lean runner for the finite diagnostics."""
from hashlib import sha256
from pathlib import Path
import re
import shutil
import subprocess

HERE = Path(__file__).resolve().parent


def lean_record(stem, scope):
    source = HERE / (stem + ".lean")
    binary = shutil.which("lean")
    if binary is None:
        raise RuntimeError("Lean 4.22.0 must be installed and available on PATH")
    repo = HERE.parent
    rel_source = source.relative_to(repo).as_posix()
    version = subprocess.check_output([binary, "--version"], encoding="utf8").strip()
    cmd = ["lean", rel_source]
    run = subprocess.run([binary, rel_source], cwd=repo, check=True,
                         capture_output=True, encoding="utf8")
    text = source.read_text(encoding="utf8")
    names = re.findall(r"^theorem (\w+)", text, re.M)
    if (not names or re.search(r"\b(sorry|admit|axiom)\b", text) or
            re.search(r"sorryAx|warning:", run.stdout + run.stderr) or
            not all(f"'{stem}.{name}'" in run.stdout for name in names)):
        raise AssertionError(run.stdout)
    return dict(version=version, command=cmd, exitCode=run.returncode,
                sourceSHA256=sha256(source.read_bytes()).hexdigest(), theorems=names,
                stdout=run.stdout, stderr=run.stderr, scope=scope)
