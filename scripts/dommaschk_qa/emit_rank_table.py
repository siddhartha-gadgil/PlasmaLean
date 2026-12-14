#!/usr/bin/env python3
"""Emit the table of the 120 jets of the QA2R field at x_* = (1, 0, 1/32).

Reads the Lean data module `PlasmaLean/Design/DommaschkQA2RData.lean` (basis potentials `P k`,
`scale`, `candidate`), mirrors the formal derivatives of `CylAlgebra` exactly (integer and
rational arithmetic, Python standard library only) and writes
`PlasmaLean/Design/DommaschkQA2RRankData.lean` with

* `tabData i : List ℚ`, the values `∂_α B_i(x_*)` for the 40 ordered multi-indices `α` with
  `|α| ≤ 3`, indexed by `code α` (`code [] = 0`, `code (j :: α) = 1 + j + 3 code α`);
and `PlasmaLean/Design/DommaschkQA2RSharpData.lean` with the inverse `Ninv` of the matrix
`M(x_*)` with rows `∇q, ∇p, ∇w` (for the sharp constant; large numerals are written in base
`10^60` with `big`, to respect the line-length limit).

The table is untrusted: Lean re-checks every entry by kernel evaluation
(`DommaschkQA2RRankCheck00`-`22`), and `N M = M N = I` likewise. The script also prints R(B)(x_*)
and mu_* for comparison with the paper.
"""
import itertools
import re
import sys
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SRC = ROOT / "PlasmaLean/Design/DommaschkQA2RData.lean"
OUT = ROOT / "PlasmaLean/Design/DommaschkQA2RRankData.lean"
OUT2 = ROOT / "PlasmaLean/Design/DommaschkQA2RSharpData.lean"

src = SRC.read_text()
P = {}
for m in re.finditer(r"@\[expose\] def P(\d+) : CylPoly :=\s*\[(.*?)\]\n", src, re.S):
    P[int(m.group(1))] = [tuple(int(v.strip().strip("()")) for v in t.split(","))
                          for t in re.findall(r"⟨(.*?)⟩", m.group(2))]
assert len(P) == 42


def vec(name):
    body = re.search(r"def " + name + r" : Fin 42 → ℚ :=\s*!\[(.*?)\]", src, re.S).group(1)
    return [F(x.strip().replace(" ", "")) for x in body.split(",")]


scale, cand = vec("scale"), vec("candidate")


def nsub(a, b):
    return max(a - b, 0)


def dx(m):
    c, a, b, j, s, q = m
    return [(c * a, nsub(a, 1), b, j, s, q), (c * 2 * s, a + 1, b, j, s - 1, q),
            (c * 2 * q, a + 1, b, j, s - 1, nsub(q, 1))]


def dy(m):
    c, a, b, j, s, q = m
    return [(c * b, a, nsub(b, 1), j, s, q), (c * 2 * s, a, b + 1, j, s - 1, q),
            (c * 2 * q, a, b + 1, j, s - 1, nsub(q, 1))]


def dz(m):
    c, a, b, j, s, q = m
    return [(c * j, a, b, nsub(j, 1), s, q)]


D = [dx, dy, dz]


def d(i, f):
    return [n for m in f for n in D[i](m)]


def dF(i, f):
    return [n for n in d(i, f) if n[0] != 0]


def applyD(al, f):
    for j in reversed(al):
        f = dF(j, f)
    return f


ZS = F(1, 32)


def evalPt(f):
    return sum((F(m[0]) * ZS ** m[3] for m in f if m[2] == 0 and m[5] == 0), F(0))


TOR = [[(-1, 0, 1, 0, -1, 0)], [(1, 1, 0, 0, -1, 0)], []]


def comp(i):
    return [(F(1), TOR[i])] + [(cand[k] * scale[k], d(i, P[k])) for k in range(42)]


def jv(i, al):
    return sum((c * evalPt(applyD(al, f)) for c, f in comp(i) if c != 0), F(0))


def code(al):
    return 0 if not al else 1 + al[0] + 3 * code(al[1:])


IDX = [al for n in range(4) for al in itertools.product(range(3), repeat=n)]
tab = {}
for i in range(3):
    row = [None] * 40
    for al in IDX:
        row[code(al)] = jv(i, al)
    assert all(v is not None for v in row)
    tab[i] = row


def t(i, al):
    return tab[i][code(al)]


# expressions: ('v', i, al), ('c', q), ('+', a, b), ('*', a, b) -- mirrors RankJet.Ex
def der(j, e):
    if e[0] == "v":
        return ("v", e[1], (j,) + e[2])
    if e[0] == "c":
        return ("c", F(0))
    if e[0] == "+":
        return ("+", der(j, e[1]), der(j, e[2]))
    return ("+", ("*", der(j, e[1]), e[2]), ("*", e[1], der(j, e[2])))


def ev(e):
    if e[0] == "v":
        return t(e[1], e[2])
    if e[0] == "c":
        return e[1]
    if e[0] == "+":
        return ev(e[1]) + ev(e[2])
    return ev(e[1]) * ev(e[2])


def V(i):
    return ("v", i, ())


def along(e):
    return ("+", ("+", ("*", V(0), der(0, e)), ("*", V(1), der(1, e))), ("*", V(2), der(2, e)))


qE = ("+", ("+", ("*", V(0), V(0)), ("*", V(1), V(1))), ("*", V(2), V(2)))
pE = along(qE)
wE = along(pE)
M = [[ev(der(j, e)) for j in range(3)] for e in (qE, pE, wE)]


def det3(A):
    a, b, c = A
    return (a[0] * (b[1] * c[2] - b[2] * c[1]) + a[1] * (b[2] * c[0] - b[0] * c[2])
            + a[2] * (b[0] * c[1] - b[1] * c[0]))


R = det3(M)
adj = [[None] * 3 for _ in range(3)]
for r in range(3):
    for c in range(3):
        mm = [[M[rr][cc] for cc in range(3) if cc != r] for rr in range(3) if rr != c]
        adj[r][c] = (-1) ** (r + c) * (mm[0][0] * mm[1][1] - mm[0][1] * mm[1][0])
N = [[adj[r][c] / R for c in range(3)] for r in range(3)]
assert all(sum(M[r][k] * N[k][c] for k in range(3)) == (1 if r == c else 0)
           for r in range(3) for c in range(3))
S = sum(sum(N[r]) ** 2 for r in range(3))
print("R(B)(x*) =", float(R), file=sys.stderr)
print("mu*      =", float(S) ** -0.5, file=sys.stderr)


def lit(q):
    return f"({q.numerator} / {q.denominator} : ℚ)"


BASE = 10 ** 60


def bignat(n):
    digits = []
    while True:
        digits.append(n % BASE)
        n //= BASE
        if n == 0:
            break
    return "big [" + ", ".join(str(d) for d in reversed(digits)) + "]"


def biglit(q):
    sign = "-" if q < 0 else ""
    return f"({sign}(({bignat(abs(q.numerator))} : ℕ) : ℚ) / ({bignat(q.denominator)} : ℕ))"


def wrap_tokens(text, indent):
    lines, cur = [], indent
    for tok in text.split(" "):
        if len(cur) + len(tok) + 1 > 100:
            lines.append(cur.rstrip())
            cur = indent + "  "
        cur += tok + " "
    lines.append(cur.rstrip())
    return "\n".join(lines)


def lean_list(vals, indent):
    lines, cur = [], indent + "["
    for k, v in enumerate(vals):
        piece = lit(v) + ("," if k < len(vals) - 1 else "]")
        if len(cur) + len(piece) + 1 > 100:
            lines.append(cur.rstrip())
            cur = indent + "  "
        cur += piece + " "
    lines.append(cur.rstrip())
    return "\n".join(lines)


rows = "\n".join(
    f"  {'|' } {i} =>\n" + lean_list(tab[i], "    ") for i in range(3))
nrows = ",\n".join(
    wrap_tokens("[" + ", ".join(biglit(v) for v in N[r]) + "]", "    ") for r in range(3))
OUT.write_text(f"""/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.DommaschkQA2RJet

/-!
# Table of the 120 jets of the QA2R field at `x_* = (1, 0, 1/32)` (generated file)

**Generated** by `scripts/dommaschk_qa/emit_rank_table.py` (do not edit by hand) from
`DommaschkQA2RData`. `tab i α` is the claimed value of `∂_α B_i(x_*)` for `|α| ≤ 3`; every entry
is re-checked against `jvQ i α` by kernel evaluation in `DommaschkQA2RRankCheck00`–`22`.
-/

public section
namespace PlasmaLean.Design.DommaschkQA2R

/-- Position of a multi-index of length `≤ 3` in the table. -/
@[expose] def code : List (Fin 3) → ℕ
  | [] => 0
  | j :: α => 1 + j + 3 * code α

/-- The tabulated jet values, indexed by `code`. -/
@[expose] def tabData : Fin 3 → List ℚ
{rows}

/-- The tabulated jets `∂_α B_i(x_*)`. -/
@[expose] def tab (i : Fin 3) (α : List (Fin 3)) : ℚ := (tabData i).getD (code α) 0

end PlasmaLean.Design.DommaschkQA2R
""")
OUT2.write_text(f"""/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.DommaschkQA2RJet

/-!
# The inverse of `M(x_*)` for the QA2R field (generated file)

**Generated** by `scripts/dommaschk_qa/emit_rank_table.py` (do not edit by hand). `Ninv` is the
claimed inverse of the matrix `M(x_*)` with rows `∇q, ∇p, ∇w`; `N M = M N = I` is checked by
kernel evaluation in `DommaschkQA2RRank`. Large numerals are written in base `10^60` (`big`).
-/

public section
namespace PlasmaLean.Design.DommaschkQA2R

/-- A natural number from its base-`10^60` digits, most significant first. -/
@[expose] def big (l : List ℕ) : ℕ := l.foldl (fun a c => a * 10 ^ 60 + c) 0

/-- The rows of the claimed inverse of `M(x_*)`. -/
@[expose] def NinvRows : List (List ℚ) := [
{nrows}]

/-- The claimed inverse of `M(x_*)`. -/
@[expose] def Ninv (r c : Fin 3) : ℚ := (NinvRows.getD r []).getD c 0

end PlasmaLean.Design.DommaschkQA2R
""")
print("wrote", OUT, OUT2, file=sys.stderr)
