#!/usr/bin/env python3
"""Emit the Lean transcription of the paper's definition of the QA2R field.

Reads `scripts/dommaschk_qa/qa2r_field.txt` (the ancillary file of the exterior-rigidity paper:
records `k=… trig=… m=… a_k=…` followed by term lines `c p i j`, meaning
`V_k = trig(m φ) Σ c R^p (ln R)^i z^j`) and writes
`PlasmaLean/Design/DommaschkQA2RPaperData.lean`, one Lean line per term line, plus the scale
factors `Lk` (lcm of the denominators, untrusted: Lean re-checks everything by kernel
evaluation in `DommaschkQA2RPaper`). Standard library only.
"""
import math
import sys
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SRC = ROOT / "scripts/dommaschk_qa/qa2r_field.txt"
OUT = ROOT / "PlasmaLean/Design/DommaschkQA2RPaperData.lean"
DATA = ROOT / "PlasmaLean/Design/DommaschkQA2RData.lean"

lines = SRC.read_text().splitlines()
header = [l for l in lines if l.startswith("#")]
recs = []
for l in lines:
    if l.startswith("#") or not l.strip():
        continue
    if l.startswith("k="):
        f = l.split()
        kv = dict(x.split("=", 1) for x in f if "=" in x)
        recs.append({"k": int(kv["k"]), "label": f[1], "trig": kv["trig"], "m": int(kv["m"]),
                     "a": F(kv["a_k"]), "terms": [], "raw": l.strip()})
    else:
        c, p, i, j = l.split()
        recs[-1]["terms"].append((F(c), int(p), int(i), int(j), l.strip()))
assert [r["k"] for r in recs] == list(range(42))

import re
src = DATA.read_text()
body = re.search(r"def scale : Fin 42 → ℚ :=\s*!\[(.*?)\]", src, re.S).group(1)
scale = [F(x.strip().replace(" ", "")) for x in body.split(",")]


def lit(q):
    return f"{q.numerator}" if q.denominator == 1 else f"{q.numerator}/{q.denominator}"


out = []
out.append("""/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.CylTrig

/-!
# The QA2R field as defined in the exterior-rigidity paper (generated file)

**Generated** by `scripts/dommaschk_qa/emit_paper_field.py` (do not edit by hand) from
`scripts/dommaschk_qa/qa2r_field.txt`, the paper's ancillary file. Each record
`k=… trig=… m=… a_k=…` becomes `rec k : PRec` (`⟨cos?, m, a_k, terms⟩`) and each term line
`c p i j` the term `⟨c, p, i, j⟩` of `c R^p (ln R)^i z^j`, in the same order. Header of the
source file:
""")
import textwrap
for h in header:
    out.extend(textwrap.wrap(h.lstrip("# ").replace("`", "'"), 92, initial_indent="    ",
                             subsequent_indent="      ", break_on_hyphens=False))
out.append("""-/

public section
namespace PlasmaLean.Design.DommaschkQA2R
open PlasmaLean.Fields.CylAlgebra
""")
Ls = []
for r in recs:
    dens = [scale[r["k"]].denominator] + [(t[0] / 2 ** t[2]).denominator for t in r["terms"]]
    L = 1
    for d in dens:
        L = L * d // math.gcd(L, d)
    Ls.append(L)
    out.append(f"/-- `{r['raw']}` -/")
    out.append(f"@[expose] def rec{r['k']} : PRec := ⟨{'true' if r['trig'] == 'cos' else 'false'}, "
               f"{r['m']}, {lit(r['a'])}, [")
    for n, t in enumerate(r["terms"]):
        sep = "," if n < len(r["terms"]) - 1 else "]⟩"
        out.append(f"  ⟨{lit(t[0])}, {t[1]}, {t[2]}, {t[3]}⟩{sep}")
    out.append("")
recs_list = ", ".join(f"rec{k}" for k in range(42))
wrapped = []
cur = "  !["
for k in range(42):
    piece = f"rec{k}" + ("," if k < 41 else "]")
    if len(cur) + len(piece) + 1 > 100:
        wrapped.append(cur.rstrip())
        cur = "    "
    cur += piece + " "
wrapped.append(cur.rstrip())
out.append("/-- The 42 records of the paper's definition. -/")
out.append("@[expose] def paperRec : Fin 42 → PRec :=")
out.extend(wrapped)
out.append("")
cur = "  !["
wl = []
for k, L in enumerate(Ls):
    piece = f"{L}" + ("," if k < 41 else "]")
    if len(cur) + len(piece) + 1 > 100:
        wl.append(cur.rstrip())
        cur = "    "
    cur += piece + " "
wl.append(cur.rstrip())
out.append("/-- Common denominators (untrusted; checked in `DommaschkQA2RPaper`). -/")
out.append("@[expose] def paperL : Fin 42 → ℚ :=")
out.extend(wl)
out.append("")
out.append("end PlasmaLean.Design.DommaschkQA2R")
OUT.write_text("\n".join(out) + "\n")
print("wrote", OUT, file=sys.stderr)
