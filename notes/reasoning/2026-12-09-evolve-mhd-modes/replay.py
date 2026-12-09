"""Replay theorem and axiom checks for every candidate and the winner's physical bracket."""
from pathlib import Path
import json
import re
import subprocess

ROOT = Path(__file__).resolve().parent
records = [json.loads(line) for line in (ROOT / "archive.jsonl").read_text().splitlines()]
context = (ROOT / "context.lean").read_text()
parts = ["import Mathlib", context]
names = []
for index, record in enumerate(records):
    ns = f"Replay{index}"
    candidate = (ROOT / record["file"]).read_text()
    parts.extend([f"namespace {ns}", candidate, f"end {ns}"])
    names.extend(f"{ns}.{name}" for name in ["feasible", "defect_value", "score_value"])
parts.extend([(ROOT / "best/candidate.lean").read_text(), (ROOT / "analytic.lean").read_text()])
parts.extend([
    "example : modeListOK [] = false := by rfl",
    "example : modeListOK [⟨1,0,1⟩,⟨2,0,1⟩] = false := by rfl",
    "example : modeListOK [⟨1,0,0⟩,⟨0,1,1⟩] = false := by rfl",
    "example : modeListOK [⟨6,0,1⟩,⟨0,1,1⟩] = false := by rfl",
    "example : modeListOK [⟨1,0,3⟩,⟨0,1,1⟩] = false := by rfl",
    "example : modeListOK [⟨1,0,1⟩,⟨0,1,1⟩,⟨1,1,1⟩,⟨1,-1,1⟩,⟨2,1,1⟩,⟨1,2,1⟩,⟨3,1,1⟩] = false := by rfl",
])
names.extend(["PeriodicMHD.wave_second", "PeriodicMHD.wave_lap", "PeriodicMHD.shell_eigen",
              "PeriodicMHD.shell_bracket", "PeriodicMHD.winner_zero", "PeriodicMHD.score_bound",
              "PeriodicMHD.shell_pressure", "PeriodicMHD.feasible_score_bound"])
parts.extend(f"#print axioms {name}" for name in names)
result = subprocess.run(["lake", "env", "lean", "--stdin"], input="\n\n".join(parts),
                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
print(result.stdout, end="")
if result.returncode:
    raise SystemExit(result.returncode)
permitted = {"propext", "Classical.choice", "Quot.sound"}
for name in names:
    if f"'{name}' does not depend on any axioms" in result.stdout:
        continue
    match = re.search(r"'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", result.stdout)
    if match is None or set(match[1].split(", ")) - permitted:
        raise SystemExit(f"missing or nonstandard axioms for {name}")
print(f"Replayed {len(records)} candidates, audited {len(names)} theorems and rejected six invalid fixtures.")
