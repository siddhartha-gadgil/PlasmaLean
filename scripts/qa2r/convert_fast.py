"""Rewrite generated QA2R certificates to one kernel check per polynomial or Horner run.

The generated library cannot be regenerated without the workstation caches of its generators,
so this is a source-to-source rewrite of the unpacked sources. It recognises these shapes and
leaves every other module byte-identical:

* **Blocks** (format `a`): one private theorem per chunk of 12 terms,
  `private theorem P<s>_checked : Blocks F a (P.drop <s>) P<s> := by apply Blocks.chunk …` or
  `… apply DommaschkStoredPowers.checkedChunk [M.]storedPowers [M.]storedPowers_checked …`,
  closed by `theorem P_checked : Blocks F a P P0 := P0_checked`. The chunk theorems are dropped
  and `P_checked` is proved by `Fast.blocks_of_check k [P12, P24, …] (by kernel_fact)`, which
  checks the same published suffix models `P<s>` (they stay, they are public). `checkedChunk`
  only rewrites the chunk sum through `poly_eq` and then applies `Blocks.chunk`, so its
  conclusion is the same `Blocks` predicate and the stored powers are not needed by the new
  proof. The `*Stored` modules and the import of them are left as they are (format `a'`,
  808 modules, about 0.45 CPU-hours in the cost map): `storedPowers` and
  `storedPowers_checked` are public, and nothing else would change if a generator stopped
  emitting them.
* **Horner runs** (formats `c1H`, `c1V`): the private `*_atN` intermediates are dropped, every
  private `*_run` theorem keeps its statement and is proved by
  `DommaschkHornerFast.native_run_of_check` (`c1H`) or `DommaschkHornerFast.run_of_check`
  (`c1V`), and every `channel_cons` step check becomes `Fast.matches_of_checkStep`.
* **Integer Horner runs** (format `b`, `MulAdd.dyadic … (le_of_sub_toNat_zero rfl)` steps): the
  same, with `DommaschkDyadicHornerFast.run_of_check (bits := N)` and, for `channel_cons`,
  `DommaschkDyadicHornerFast.mulAdd_of_check (bits := N)`. The check is the packed run of
  `DommaschkHornerFast` at degree `length x - 1`: the generator's intermediates are exactly
  `Fast`'s rounded steps (replayed: all 582,023 in the old library), and `fits_round` proves
  that a rounded step satisfies `Fits`. A module whose intermediates were not the rounded steps
  would fail to compile, not prove something weaker.
* Already converted modules are recognised and left alone, so the tool is idempotent.

Public `def`s and theorem statements are kept byte-identical; only proofs, private declarations
and one added import line change. A module that contains an old step (`Blocks.chunk`,
`checkedChunk`, `Steps.cons (v := …)`) in any shape not matched exactly is refused: left untouched
and listed with the reason; in the old library these are 5 `ActionLaunchRegion` modules whose
last chunk proves the empty tail by rewriting (`List.drop_eq_nil_of_le`). The checks themselves
are proved in `DommaschkBounceTaylorFast` (`blocks_of_check`, `matches_of_checkStep`),
`DommaschkHornerFast` and `DommaschkDyadicHornerFast` (`run_of_check`); nothing here is
trusted, the output must be compiled.

    python3 scripts/qa2r/convert_fast.py SRC_DIR [--out DIR | --in-place] [--report F.json]

Without `--out` or `--in-place` it is a dry run.
"""
import argparse
import collections
import json
import re
import sys
from pathlib import Path

FAST = "PlasmaLean.Design.DommaschkBounceTaylorFast"
FAST_NS = "PlasmaLean.Design.DommaschkBounceTaylor.Fast"
HORNER = "PlasmaLean.Design.DommaschkHornerFast"
DYADIC = "PlasmaLean.Design.DommaschkDyadicHornerFast"
CHECK = "(by constructor <;> apply eq_of_beq <;> kernel_fact)"

CHUNK = re.compile(
    r"private theorem (\w+?)(\d+)_checked :(?: |\n    )"
    r"Blocks (⟨\d+, ?\d+⟩) (\S+) \((\w+)\.drop (\d+)\) (\w+) := by\n"
    r"  apply (Blocks\.chunk|DommaschkStoredPowers\.checkedChunk"
    r" (?P<q>(?:\w+\.)*)storedPowers (?P=q)storedPowers_checked)"
    r" (\d+) (\(ofDyadic [^\n]*?\)|\w+) (\(constant 0\)|\w+)\n"
    r"  · constructor <;> apply eq_of_beq <;> kernel_fact\n"
    r"  · exact (Blocks\.nil|\w+)\n"
    r"  · constructor <;> apply eq_of_beq <;> kernel_fact\n")
FINAL = re.compile(r"^theorem (\w+) : Blocks (⟨\d+, ?\d+⟩) (\S+) (\w+) (\w+) := (\w+)_checked$",
                   re.M)

AT_DEF = re.compile(r"^private def \w+_at\d+ : Model := .*\n", re.M)
RUN = re.compile(r"^private theorem (\w+)_run : (DommaschkVariableHorner\.)?Run .* := by$")
RUN_CONS = re.compile(r"^  apply (DommaschkVariableHorner\.)?Run\.cons$")
STEP = re.compile(r"^  apply (DommaschkVariableHorner\.)?Steps\.cons \(v := \w+_at\d+\) "
                  + re.escape(CHECK) + "$")
NIL = re.compile(r"^  exact (DommaschkVariableHorner\.)?Steps\.nil _$")
CHANNEL = re.compile(r"^  apply (DommaschkVariableHorner\.)?channel_cons .*"
                     + re.escape(CHECK) + "$")

DCHECK = (r"\(Certificates\.DyadicHornerStep\.MulAdd\.dyadic \(bits := (\d+)\) "
          r"\(Certificates\.DyadicHornerStep\.le_of_sub_toNat_zero rfl\)\)")
DRUN = re.compile(r"^private theorem (\w+)_run : DommaschkDyadicHorner\.Run .* := by$")
DRUN_CONS = re.compile(r"^  apply DommaschkDyadicHorner\.Run\.cons$")
DSTEP = re.compile(r"^  apply DommaschkDyadicHorner\.Steps\.cons \(v := \w+_at\d+\) "
                   + DCHECK + "$")
DNIL = re.compile(r"^  exact DommaschkDyadicHorner\.Steps\.nil _$")
DCHANNEL = re.compile(r"^(  apply DommaschkDyadicHorner\.channel_cons .*)" + DCHECK + "$")

OLD = re.compile(r"^\s*(?:apply|exact|refine) [\w.]*"
                 r"(?:Blocks\.chunk|checkedChunk|Steps\.cons \(v :=)", re.M)


class Refuse(Exception):
    pass


def blocks(text):
    """Replace every chunk chain by one `Fast.blocks_of_check`; returns (text, kinds)."""
    chains = collections.defaultdict(list)
    for m in CHUNK.finditer(text):
        name, start, fmt, inp, poly, drop, out, how, _, k, _, tail, exact = m.groups()
        if name != poly or drop != start or out != name + start:
            raise Refuse(f"chunk {name}{start}: unexpected names")
        chains[poly].append((int(start), fmt, inp, int(k), tail, exact, how))
    if not chains:
        return text, set()
    kinds = set()
    for poly, cs in chains.items():
        cs.sort()
        k, fmt, inp = cs[0][3], cs[0][1], cs[0][2]
        if [c[0] for c in cs] != list(range(0, k * len(cs), k)):
            raise Refuse(f"{poly}: chunks do not tile in steps of {k}")
        for j, (start, f, i, kk, tail, exact, how) in enumerate(cs):
            last = j == len(cs) - 1
            want = "(constant 0)" if last else f"{poly}{start + k}"
            if (f, i, kk) != (fmt, inp, k) or tail != want or \
                    exact != ("Blocks.nil" if last else f"{want}_checked"):
                raise Refuse(f"{poly}{start}: chunk does not continue the chain")
            kinds.add("stored" if how.startswith("Dommaschk") else "plain")
        fin = next((m for m in FINAL.finditer(text) if m[4] == poly), None)
        if fin is None or (fin[2], fin[3], fin[5], fin[6]) != (fmt, inp, poly + "0", poly + "0"):
            raise Refuse(f"{poly}: no matching public `Blocks` theorem")

    def final(m):
        name, fmt, inp, poly, out0, _ = m.groups()
        if poly not in chains:
            return m[0]
        k = chains[poly][0][3]
        rest = ", ".join(f"{poly}{s}" for s, *_ in chains[poly][1:])
        return (f"theorem {name} : Blocks {fmt} {inp} {poly} {out0} :=\n"
                f"  {FAST_NS}.blocks_of_check {k} [{rest}] (by kernel_fact)")
    kept, at = [], 0
    for m in CHUNK.finditer(text):
        # drop one of the two blank lines around a removed theorem
        blank = text[m.start() - 2:m.start()] == "\n\n" and text[m.end():m.end() + 1] == "\n"
        end = m.end() + blank
        kept.append(text[at:m.start()])
        at = end
    text = "".join(kept) + text[at:]
    return FINAL.sub(final, text), kinds


def horner(text):
    """Replace every Horner run and `channel_cons` step check; returns (text, kinds)."""
    if "Steps.cons (v :=" not in text:
        return text, set()
    lines, out, i, kinds = text.split("\n"), [], 0, set()
    while i < len(lines):
        line = lines[i]
        m = RUN.match(line)
        if m:
            variable = m[2] is not None
            j = i + 1
            if not RUN_CONS.match(lines[j]):
                raise Refuse(f"line {j + 1}: unexpected run proof")
            j += 1
            while STEP.match(lines[j]):
                j += 1
            if not NIL.match(lines[j]):
                raise Refuse(f"line {j + 1}: unexpected Horner step")
            kinds.add("c1V" if variable else "c1H")
            out += [line[:-len(" by")],
                    f"  {HORNER}.{'run_of_check' if variable else 'native_run_of_check'} "
                    "(by kernel_fact)"]
            i = j + 1
            continue
        if CHANNEL.match(line):
            line = (line[:-len(CHECK)]
                    + f"({FAST_NS}.matches_of_checkStep (by kernel_fact))")
        out.append(line)
        i += 1
    text = AT_DEF.sub("", "\n".join(out))
    if re.search(r"\b\w+_at\d+\b", text):
        raise Refuse("an intermediate `_atN` is still referenced")
    if CHECK in text:
        raise Refuse("a step check outside a recognised run or `channel_cons` line")
    return text, kinds


def dyadic(text):
    """Replace every format-b run and `channel_cons` step check; returns (text, kinds)."""
    if "DommaschkDyadicHorner.Steps.cons" not in text:
        return text, set()
    bits = set(re.findall(DCHECK, text))
    if len(bits) != 1:
        raise Refuse(f"format b with step precisions {sorted(bits)}")
    bits = bits.pop()
    lines, out, i = text.split("\n"), [], 0
    while i < len(lines):
        line = lines[i]
        if DRUN.match(line):
            j = i + 1
            if not DRUN_CONS.match(lines[j]):
                raise Refuse(f"line {j + 1}: unexpected format-b run proof")
            j += 1
            while DSTEP.match(lines[j]):
                j += 1
            if not DNIL.match(lines[j]):
                raise Refuse(f"line {j + 1}: unexpected format-b step")
            out += [line[:-len(" by")],
                    f"  {DYADIC}.run_of_check (bits := {bits}) (by kernel_fact)"]
            i = j + 1
            continue
        m = DCHANNEL.match(line)
        if m:
            line = m[1] + f"({DYADIC}.mulAdd_of_check (bits := {bits}) (by kernel_fact))"
        out.append(line)
        i += 1
    text = AT_DEF.sub("", "\n".join(out))
    if re.search(r"\b\w+_at\d+\b", text):
        raise Refuse("an intermediate `_atN` is still referenced")
    if "MulAdd.dyadic" in text:
        raise Refuse("a `MulAdd.dyadic` step outside a recognised run or `channel_cons` line")
    return text, {"b"}


def add_import(text, module):
    if f"public import {module}\n" in text:
        return text
    imports = list(re.finditer(r"^public import \S+$", text, re.M))
    if not imports:
        raise Refuse("no `public import` line")
    at = imports[-1].end()
    return text[:at] + f"\npublic import {module}" + text[at:]


def convert(text):
    """(new text, format) or raises Refuse; format None when there is nothing to do."""
    new, kinds = blocks(text)
    if kinds:
        new = add_import(new, FAST)
    new, dk = dyadic(new)
    if dk:
        new = add_import(new, DYADIC)
    kinds |= dk
    new, hk = horner(new)
    if hk:
        new = add_import(new, HORNER)
    kinds |= hk
    if OLD.search(new):
        raise Refuse("old step in an unrecognised shape")
    if not kinds:
        return text, None
    fmt = "+".join(sorted(kinds))
    return new, {"plain": "a", "stored": "a (stored)", "plain+stored": "a (mixed)"}.get(fmt, fmt)


def main():
    p = argparse.ArgumentParser(description=__doc__,
                                formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("src", type=Path)
    g = p.add_mutually_exclusive_group()
    g.add_argument("--out", type=Path)
    g.add_argument("--in-place", action="store_true")
    p.add_argument("--report", type=Path)
    a = p.parse_args()
    count, refused, report = collections.Counter(), {}, {}
    for f in sorted(a.src.rglob("*.lean")):
        rel = f.relative_to(a.src)
        text = f.read_text()
        try:
            new, fmt = convert(text)
        except Refuse as e:
            refused[str(rel)] = str(e)
            count["refused"] += 1
            new, fmt = text, None
        else:
            if fmt is None:
                marks = (f"{FAST_NS}.blocks_of_check", f"{HORNER}.", f"{DYADIC}.")
                done = any(m in text for m in marks)
                count["already fast" if done else "other (untouched)"] += 1
            else:
                count[fmt] += 1
                report[str(rel)] = fmt
        if a.in_place and new != text:
            f.write_text(new)
        elif a.out:
            dst = a.out / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_text(new)
    for k, v in sorted(count.items()):
        print(f"{v:7d}  {k}")
    for k, v in sorted(refused.items()):
        print(f"refused {k}: {v}", file=sys.stderr)
    if a.report:
        a.report.write_text(json.dumps(dict(counts=count, converted=report, refused=refused),
                                       indent=1))


if __name__ == "__main__":
    main()
