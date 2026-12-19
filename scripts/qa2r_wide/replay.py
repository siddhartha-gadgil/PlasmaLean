"""Replay the wide-tube certificates of the QA2R label-0.474 forward trace from the repository.

    python3 scripts/qa2r_wide/replay.py [--jobs 20]

1. unpack `generated/qa2r_wide/WideTube.tar.zst` if the sources are not there, and check every
   source against `MANIFEST.sha256`;
2. `lake build WideTube.DommaschkWideTubeRows000Band` (library `QA2RWide`; about 170 CPU-hours
   from scratch, about 2.5 GB per Lean process);
3. run `scripts/check_axioms_qa2r_wide.lean` (a `module`) once per batch, with `import all` of the
   batch's modules and a plain `import` of all others; the batches partition the manifest and have
   an estimated memory under `--audit-gb` (see `audit_batches` in `scripts/qa2r/replay.py`);
4. write `generated/qa2r_wide/replay-report.json`.

Reads nothing under `/tmp` and no campaign cache. Needs the `zstd` command. The band module also
imports `CommonLittlejohnCache` of the library `QA2RGenerated`, so a cold replay needs the
sources of `generated/qa2r/` unpacked first (`scripts/qa2r/replay.py`).
"""
import argparse
import hashlib
import importlib.util
import json
import os
import re
import resource
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "generated/qa2r_wide"
TOP = "WideTube.DommaschkWideTubeRows000Band"
spec = importlib.util.spec_from_file_location("qa2r_replay", ROOT / "scripts/qa2r/replay.py")
qa2r = importlib.util.module_from_spec(spec)
spec.loader.exec_module(qa2r)


def source(module):
    """Source of a generated module (`WideTube` or `QA2RGenerated`), or None."""
    path = (OUT if module.startswith("WideTube.") else ROOT / "generated/qa2r") / (module.replace(".", "/") + ".lean")
    return path if path.exists() else None


def import_graph(modules):
    deps, public_deps, stack = {}, {}, list(modules)
    while stack:
        m = stack.pop()
        if m not in deps:
            path = source(m)
            deps[m] = [d for d in qa2r.imports(path) if source(d)] if path else []
            public_deps[m] = [d for d in qa2r.imports(path, public=True) if source(d)] if path else []
            stack.extend(deps[m])
    return deps, public_deps


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    parser.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 4) - 4))
    parser.add_argument("--audit-gb", type=float, default=12, help="estimated memory per audit run")
    parser.add_argument("--top", default=TOP, help="build and audit this module and what it imports\n"
                        "(a partial replay: modules of the manifest outside its closure are not checked)")
    args = parser.parse_args()
    started = time.time()
    if not any((OUT / "WideTube").glob("*.lean")):
        subprocess.run("zstd -d --long=27 -q -c WideTube.tar.zst | tar xf -", shell=True, cwd=OUT, check=True)
    listed = dict(reversed(l.split("  ", 1)) for l in (OUT / "MANIFEST.sha256").read_text().splitlines())
    present = {str(p.relative_to(OUT)) for p in (OUT / "WideTube").glob("*.lean")}
    if present != set(listed):
        sys.exit(f"manifest mismatch: {len(present - set(listed))} extra, {len(set(listed) - present)} missing")
    for rel, digest in listed.items():
        if hashlib.sha256((OUT / rel).read_bytes()).hexdigest() != digest:
            sys.exit(f"hash mismatch: {rel}")
    env = {**os.environ, "LEAN_NUM_THREADS": str(args.jobs)}
    t0 = time.time()
    with (OUT / "replay.log").open("w") as log:
        if subprocess.run(["lake", "build", args.top], cwd=ROOT, env=env, stdout=log,
                          stderr=subprocess.STDOUT).returncode:
            sys.exit("lake build failed; see generated/qa2r_wide/replay.log")
    build_seconds = round(time.time() - t0)
    used = resource.getrusage(resource.RUSAGE_CHILDREN)
    build_cpu, build_peak = used.ru_utime + used.ru_stime, used.ru_maxrss
    t0 = time.time()
    modules = sorted(rel[:-5].replace("/", ".") for rel in listed)
    deps, public_deps = import_graph(modules)
    if args.top != TOP:
        modules = sorted(m for m in qa2r.closure([args.top], deps) if m.startswith("WideTube."))
    preloaded = qa2r.closure(modules, public_deps)
    batches = qa2r.audit_batches([modules], deps, public_deps, args.audit_gb, preloaded)
    template = (ROOT / "scripts/check_axioms_qa2r_wide.lean").read_text().splitlines(keepends=True)
    marked = [i for i, line in enumerate(template) if line.rstrip().endswith("-- BATCH")]
    if len(marked) != 1:
        sys.exit("scripts/check_axioms_qa2r_wide.lean: expected one import marked BATCH")
    # A partial replay names only the theorems of audited modules and counts those modules.
    owner = re.compile(r"#print axioms PlasmaLean\.Design\.(\w+)\.")
    template = [line for line in template
                if not owner.match(line) or f"WideTube.{owner.match(line)[1]}" in modules]
    named = sum(1 for line in template if owner.match(line))
    if args.top != TOP:
        template = [line.replace('(← IO.FS.lines "generated/qa2r_wide/MANIFEST.sha256").size',
                                 str(len(modules))) for line in template]
    counts, summary = {}, ""
    for i, (batch, _) in enumerate(batches):
        lines, members = list(template), set(batch)
        lines[marked[0]] = "".join(f"import {'all ' if m in members else ''}{m}\n" for m in modules)
        script = ROOT / f".lake/qa2r-wide-audit{i}.lean"
        script.write_text("".join(lines))
        audit = subprocess.run(["lake", "env", "lean", str(script)], cwd=ROOT, capture_output=True, text=True)
        text = " ".join((audit.stdout + audit.stderr).split())
        standard = text.count("depends on axioms: [propext, Classical.choice, Quot.sound]")
        if audit.returncode or "wide-tube axiom audit passed" not in text or standard != named:
            sys.exit(f"axiom audit failed (batch {i}):\n" + audit.stdout[-2000:] + audit.stderr[-2000:])
        for line in audit.stdout.splitlines():
            if line.startswith("module "):
                _, name, n = line.split()
                counts[name] = max(counts.get(name, 0), int(n))
        summary = text[text.index("QA2R wide-tube axiom audit passed"):].split(" 'PlasmaLean")[0]
    audit_peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    if set(counts) != set(modules):
        sys.exit(f"audit coverage: {len(set(modules) - set(counts))} modules not imported")
    slabs = re.search(r"modules; (\d+ slabs[^.]*)\.", summary)[1]
    summary = (f"QA2R wide-tube axiom audit passed: {sum(counts.values())} declarations in {len(counts)} "
               f"modules; {slabs}; {len(batches)} audit runs.")
    git = lambda *a: subprocess.check_output(["git", *a], cwd=ROOT, text=True).strip()
    report = dict(
        audit=summary, modules=len(listed), top=args.top, build_seconds=build_seconds, jobs=args.jobs,
        build_cpu_seconds=round(build_cpu), peak_rss_gb=round(max(build_peak, audit_peak) / 2**20, 2),
        audit_seconds=round(time.time() - t0),
        commit=git("rev-parse", "HEAD"),
        dirty=bool(git("status", "--porcelain", "--", ".", ":!generated/qa2r_wide/replay-report.json")),
        lean=subprocess.check_output(["lake", "env", "lean", "--version"], cwd=ROOT, text=True).strip(),
        manifest_sha256=hashlib.sha256((OUT / "MANIFEST.sha256").read_bytes()).hexdigest(),
        date=time.strftime("%Y-%m-%d"), wall_seconds=round(time.time() - started))
    (OUT / "replay-report.json").write_text(json.dumps(report, indent=1) + "\n")
    print(json.dumps(report, indent=1))


if __name__ == "__main__":
    main()
