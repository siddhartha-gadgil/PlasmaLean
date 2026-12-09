"""Materialize the stated evolutionary operators and kernel-checkable scores."""
from pathlib import Path
from itertools import combinations
from collections import Counter
import sys

BASE = Path(__file__).resolve().parent
SHELL5 = [(1, 2), (2, 1), (1, -2), (2, -1)]
SHELL25 = [(3, 4), (4, 3), (3, -4), (4, -3), (0, 5), (5, 0)]


def key(x, y):
    return (-x, -y) if x < 0 or (x == 0 and y < 0) else (x, y)


def defect(modes):
    coeffs = Counter()
    for (x, y, a), (u, v, b) in combinations(modes, 2):
        w = a * b * (x*x + y*y - u*u - v*v) * (x*v - y*u)
        coeffs[key(x-u, y-v)] += w
        coeffs[key(x+u, y+v)] -= w
    return sum(abs(value) for value in coeffs.values())


def emit(gen, name, dirs, parents, strategy, amps=None):
    amps = amps or [1] * len(dirs)
    modes = [(*k, a) for k, a in zip(dirs, amps, strict=True)]
    d = defect(modes)
    score = 100 * len(modes) // (1 + d)
    entries = ", ".join(f"⟨{x}, {y}, {a}⟩" for x, y, a in modes)
    parent_line = f"-- evolve: parents = {parents}".rstrip()
    code = (
        f"{parent_line}\n-- evolve: strategy = {strategy}\n"
        f"def candidate : List FlowMode := [{entries}]\n"
        "theorem feasible : modeListOK candidate = true := by rfl\n"
        f"theorem defect_value : coeffDefect candidate = {d} := by rfl\n"
        f"theorem score_value : modeScore candidate = {score} := by rfl\n"
    )
    (BASE / f"generations/gen-{gen:03}/candidates/{name}.lean").write_text(code)


def generation(gen):
    if gen == 0:
        emit(0, "axes", [(1,0),(0,1)], "", "known equal shell")
        emit(0, "mixed_axes", [(1,0),(0,2)], "", "deliberate unequal-shell obstruction")
        emit(0, "oblique", SHELL5[:2], "", "primitive oblique shell-five seed")
        emit(0, "diagonals", [(1,1),(1,-1)], "", "quarter turn")
        emit(0, "large_oblique", SHELL25[:2], "", "shell-twenty-five seed")
    elif gen == 1:
        emit(1, "reflect_five", SHELL5[:3], "gen-000/oblique", "reflect one direction")
        emit(1, "paired_five", SHELL5, "gen-000/oblique", "crossover with its reflected pair")
        emit(1, "paired_twentyfive", SHELL25[:4], "gen-000/large_oblique", "crossover with reflected pair", [1,2,-1,1])
        emit(1, "shell25_axis", SHELL25[:2] + [(0,5)], "gen-000/large_oblique, gen-000/axes", "rescale an axis to the recipient shell")
        emit(1, "bad_crossover", SHELL5[:2] + [(0,5)], "gen-000/oblique, gen-000/axes", "control with unmatched radius")
        emit(1, "two_shells", SHELL25[:2] + SHELL5[:2], "gen-000/large_oblique, gen-000/oblique", "combine two oblique shells")
        emit(1, "signed_diagonals", [(1,1),(1,-1),(0,2)], "gen-000/diagonals, gen-000/mixed_axes", "change amplitude and include an off-shell mode", [-2,1,1])
    elif gen == 2:
        emit(2, "five_directions", SHELL25[:5], "gen-001/paired_twentyfive, gen-001/shell25_axis", "union on shell twenty-five")
        emit(2, "six_directions", SHELL25, "gen-001/paired_twentyfive, gen-001/shell25_axis", "union and insert rotated axis")
        emit(2, "signed_six", SHELL25, "gen-001/paired_twentyfive, gen-001/shell25_axis", "signed unequal amplitudes retained", [1,2,-1,1,2,-1])
        emit(2, "bad_six", SHELL25[:5] + [(1,0)], "gen-001/paired_twentyfive, gen-001/shell25_axis", "unscaled axis control")
        emit(2, "four_plus_axis", SHELL5 + [(0,1)], "gen-001/paired_five, gen-000/axes", "introduce a foreign fundamental")
    else:
        raise ValueError(gen)


if __name__ == "__main__":
    generation(int(sys.argv[1]))
