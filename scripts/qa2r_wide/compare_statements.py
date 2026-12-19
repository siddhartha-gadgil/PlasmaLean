"""Check that two builds of wide-tube modules publish the same declarations.

    compare_statements.py dump OUT.tsv MODULE...      # needs LEAN_PATH; one Lean run
    compare_statements.py diff OLD.tsv NEW.tsv
    compare_statements.py sources OLD_DIR NEW_DIR [--slabs 0-7]

`dump` imports the given `WideTube` modules and lists every declaration they own: kind, name,
whether it is private, and SHA-256 of the kernel type and (for definitions) of the kernel value.
`diff` compares two dumps on their non-private declarations: same kinds, types and definition
values; theorem proofs may differ. `sources` does the same on the source text of two generated
trees (one module per slab part, or merged): the text of every public `def`/`abbrev` and the
statement (up to `:=`) of every public `theorem`, keyed by namespace and name.
"""
import hashlib
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

LEAN = r"""
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mods : Array Name := #[{mods}]
  let out ← IO.FS.Handle.mk "{out}" .write
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless mods.contains env.allImportedModuleNames[idx.toNat]! do continue
    let kind := match info with
      | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .opaqueInfo _ => "opaque"
      | .axiomInfo _ => "axiom" | _ => "other"
    let value := match info with
      | .defnInfo d => toString d.value | _ => ""
    out.putStrLn s!"{{kind}}\t{{name}}\t{{isPrivateName name}}\t{{toString info.type}}\t{{value}}"
"""


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()[:16]


def dump(out, modules):
    with tempfile.TemporaryDirectory() as tmp:
        raw = Path(tmp) / "decls.tsv"
        src = Path(tmp) / "Dump.lean"
        src.write_text("import Lean\n" + "".join(f"import WideTube.{m}\n" for m in modules) +
                       LEAN.format(mods=", ".join(f"`WideTube.{m}" for m in modules), out=raw))
        subprocess.run(["lean", "-j1", str(src)], check=True, env={**os.environ, "LEAN_NUM_THREADS": "1"})
        rows = []
        for line in raw.read_text().split("\n"):
            if line:
                kind, name, private, typ, value = line.split("\t", 4)
                rows.append("\t".join([kind, name, private, digest(typ),
                                       digest(value) if kind == "def" else "-"]))
    Path(out).write_text("\n".join(sorted(rows)) + "\n")
    print(f"{len(rows)} declarations of {len(modules)} modules -> {out}")


def load(path):
    rows = [line.split("\t") for line in Path(path).read_text().split("\n") if line]
    public = {r[1]: (r[0], r[3], r[4]) for r in rows if r[2] == "false"}
    return public, sum(r[2] == "true" for r in rows)


def report(old, new, what):
    """Shared keys must agree; keys on one side only are listed."""
    same = [k for k in old if k in new and old[k] == new[k]]
    differ = sorted(k for k in old if k in new and old[k] != new[k])
    gone, added = sorted(set(old) - set(new)), sorted(set(new) - set(old))
    print(f"{what}: {len(old)} old, {len(new)} new; {len(same)} identical, {len(differ)} differ, "
          f"{len(gone)} only old, {len(added)} only new")
    for label, keys in (("DIFFER", differ), ("ONLY OLD", gone), ("ONLY NEW", added)):
        for k in keys[:40]:
            print(f"  {label} {k}")
        if len(keys) > 40:
            print(f"  ... {len(keys) - 40} more")
    return not differ


DECL = re.compile(r"(?:@\[[^\]]*\]\s*)?(private |protected )?(noncomputable )?"
                  r"(theorem|lemma|def|abbrev|instance) (\S+)")
COMMAND = re.compile(r"^(?:/--|@\[|private |protected |noncomputable |theorem |lemma |def |abbrev |"
                     r"instance |end\b|namespace |open |set_option |section|/-!)", re.M)


def statement(text):
    """Text up to the first `:=` outside brackets."""
    depth = 0
    for i, ch in enumerate(text):
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        elif text.startswith(":=", i) and depth == 0:
            return text[:i].rstrip()
    raise ValueError(text[:200])


def declarations(path):
    """{namespace.name: (kind, text)} for the public declarations of a source file."""
    text, out, ns = path.read_text(), {}, []
    comments = [m.span() for m in re.finditer(r"/-.*?-/", text, re.S)]
    starts = [m.start() for m in COMMAND.finditer(text)
              if not any(a < m.start() < b for a, b in comments)] + [len(text)]
    for a, b in zip(starts, starts[1:]):
        chunk = text[a:b]
        if chunk.startswith("namespace "):
            ns.append(chunk.split()[1])
        elif re.match(r"end \S", chunk) and ns:
            ns.pop()
        m = DECL.match(chunk)
        if not m or m[1] == "private ":
            continue
        body = chunk[m.start(3):]
        out[".".join(ns + [m[4]])] = (m[3], statement(body) if m[3] in ("theorem", "lemma")
                                      else body.rstrip())
    return out


def sources(old_dir, new_dir, slabs):
    def wanted(name):
        found = re.search(r"(?:F|Forward)(\d{3})", name)
        return int(found[1]) in slabs if found else name.endswith(("Rows000", "Rows000Chain"))

    trees = []
    for d in (old_dir, new_dir):
        decls = {}
        for p in sorted(Path(d).glob("*.lean")):
            if wanted(p.stem):
                for k, v in declarations(p).items():
                    assert k not in decls, (p, k)
                    decls[k] = v
        trees.append(decls)
    return report(*trees, "public def/abbrev text and theorem statements")


def main():
    mode, *rest = sys.argv[1:]
    if mode == "dump":
        dump(rest[0], rest[1:])
    elif mode == "diff":
        (old, po), (new, pn) = load(rest[0]), load(rest[1])
        print(f"private declarations: {po} old, {pn} new (not compared)")
        sys.exit(0 if report(old, new, "non-private constants (kind, type, def value)") else 1)
    elif mode == "sources":
        lo, hi = map(int, (rest[3] if len(rest) > 3 else "0-7").split("-"))
        sys.exit(0 if sources(rest[0], rest[1], set(range(lo, hi + 1))) else 1)
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main()
