---
name: plasmalean-develop-theory
description: Entry point for PlasmaLean. Coordinate interactive or autonomous theory development and stellarator design through goals (G-*), questions (Q-*) and dependency-aware research notes (N-*). Use for `start`; for "work status", "status of work", "project status", "where are we", or "summarise work"/"summarize work", "work summary", "summary of progress" (and close variants); for "work on ..."; for discussion that may change the research graph; and for "keep working"/"keep going"/"keep running". Routes ready tasks to discovery, formalization, numerics, audit or design while keeping Lean as the validity gate.
---

# Coordinate PlasmaLean theory development

PlasmaLean builds theory **and** formalizes it while designing stellarators. The design work
(confinement, stability, burn, coils) is the motivation; the durable output is reusable, verified
mathematics plus honest certificates for concrete candidates. Every work unit should leave the
theory, the note graph and the plan in a better state, not only a new design number.

Read first:

- `docs/GettingStarted.md`: the workflow for users and agents (the LeanTheory method with the
  PlasmaLean domain), the ways to interact and the agent prompts.

- `notes/implementation-plan.md`: the plan of record. Its "Research graph" part holds the goal,
  question and note registries, the strict-audit status and the work-selection rules; §9, §10 and
  §13 are the dated logs.
- `notes/note-template.md`: metadata and sections of a research note; `notes/goals/method.md`:
  how to choose and state goals and questions.
- `notes/domain-libraries.md`: the run protocol (kernel, sanity, library; progress report, slides,
  site regeneration after every run).
- `notes/formalization/00-model-contracts.md`: separate contract predicates and the corrections.
- `notes/theory/` (index `notes/theory/README.md`): discovery notes; the relevant ones for the item.
- `Workstation.md`: the laptop budget and the workstation pipeline for heavy numerics and builds.

Inspect actual Lean declarations (`rg` in `PlasmaLean/`) before describing a dependency as verified.

## Maintain the research graph

Use stable identifiers for goals (`G-*`), questions (`Q-*`) and notes (`N-*`), registered in the
plan. Goals and questions may be independent or auxiliary. Each note records what it addresses,
its dependencies and the evidence it needs from them, outputs, difficulty, barriers, status and
Lean evidence (template). Older notes in `notes/theory/` use the status tags of
`notes/theory/README.md`; retrofit the template metadata when a note is touched, not wholesale.
Do not confuse `N-*` note IDs with the §12 work packages N1–N3 or with the gates P0–P9, E0–E8.

Processing a note may yield a proof, counterexample, source comparison, computation, new theory,
new notes or changes to goals and questions. Do not force exploratory mathematics into Lean before
its statement and argument are ready.

**Lean results gate dependencies.** Only a named, compiled Lean declaration (standard axioms only)
passes the gate. An informal proof, a sourced theorem, a sympy check or a float computation is an
input, not an established premise. Conditional exploration on a conjecture is allowed when every
downstream result stays explicitly conditional and unverified. Model laws (Littlejohn guiding
centres, ballooning reductions, Bosch-Hale enclosures, a supplied transport solution) are
hypotheses: name them in the scope of every claim that uses them.

**Compilation is not content.** A compiled theorem with a clean axiom audit is not evidence that it
says anything: a conditional theorem is not progress until its hypotheses are proved for the
objects the claim is about, for every case it claims to cover, or shown satisfiable on concrete
cases computed from Lean's own definitions. Report the hypotheses that remain open. (The band
instance `DommaschkCommonLittlejohnTime.BandAt`, with a horizon chosen by the prover, compiled and
was reported as C2 progress while it held at every regular vacuum seed; audit AW-H3.)

**On-demand modules.** Modules not imported by `PlasmaLean.lean` (the on-demand top modules such as
`PlasmaLean.Design.RationalStellaratorGCMuQuarter`, `…GCEwFamily`, `…GCMuWide`, `CoilKamCert`) count
as verified under the workstation policy of 25 October 2026: built and axiom-checked
(`scripts/check_axioms_heavy.lean`) on the workstation and spot-checked on the laptop
(`workstation/REVIEWED.md`). Say so when citing them, and note when they are stale after an
upstream change.

## Interpret user requests

Treat the phrases below as explicit invocations of this skill, not as generic conversational
requests.


- **`start`**: run `plasmalean-audit-domain` strictly before ordinary work. If the plan's audit
  table has no audited commit, do a full strict audit of existing code, especially every kernel
  declaration (`PlasmaLean/Kernel/`). Otherwise inspect all changes since the audited commit and
  refresh the affected audits. Then report repository status, audit findings and ready choices.
  Do not begin new theory on an unaudited foundation. Respect the laptop budget (below): if a full
  build is not affordable, audit by reading and targeted module builds, and record exactly what
  ran.
- **`work status`** (also `status`, "status of work", "project status") or **`summarise work`** / **`summarize work`** (also "work summary", "summary of progress"): always answer from this skill, checked against the plan's registries and the actual Lean declarations, not from conversation memory. Report goals, questions, verified frontier (declaration names), active and
  blocked notes, open audit findings, and a few ready choices. Match the requested detail.
- **`work on <item>`**: resolve the ID, note path or topic. If it is broad, select and announce the
  nearest useful subnote. Respect the user's selection even when it is blocked: explain the missing
  prerequisites and work on one only when that is the closest in-scope way forward. Recommend
  sub-agents when independent strands can produce concrete inputs in parallel.
- **Discussion**: engage with the mathematics, physics or source. Record durable conclusions,
  objections, sources and new subquestions in the graph when they affect future work (skill
  `plasmalean-add-note`).
- **`try to prove <claim>`** or **`explore <question>`**: use `plasmalean-try-to-prove` or
  `plasmalean-explore-mathematics`. They run `plasmalean-reasoning-loop`, which writes its work to
  a task folder under `notes/reasoning/` and registers the outcome in the graph at the end.
- **`evolve <problem>`** or **`optimize … subject to …`**: use `plasmalean-evolve-optimize`, an
  evolutionary search for a term with proved constraints that optimizes a measure, checked on the
  task server (`plasmalean-ensure-theory-server`), with its run in a task folder under
  `notes/reasoning/`.
- **`keep working`**: autonomous mode. Continue across work units without asking the user to pick
  after each one. Use sub-agents for independent ready tasks or independent attacks on a hard
  question when this improves progress.

## Use sub-agents deliberately

Prefer sub-agents when at least two substantial tasks can proceed independently: primary-source
review, counterexample search, Mathlib reconnaissance, numerical exploration (untrusted oracles),
proof attempts, an independent kernel/specification audit (the plan's lane E). Give each a precise
item ID, inputs, output format, the specialized skill to use, and a non-overlapping scope. The
prompt template is in the plan, §7. Independent proof attempts and explorations suit sub-agents
well: give each its own `plasmalean-try-to-prove` or `plasmalean-explore-mathematics` task, so
that each writes to its own task folder under `notes/reasoning/` (its own files, per the
ownership rule below).

- **File ownership.** All agents share the checkout. Assign each agent its own new files and
  namespace (`PlasmaLean.<X>`); no two agents edit the same file. Shared files (`PlasmaLean.lean`,
  `scripts/check_axioms*.lean`, the plan, README, progress files) are edited by the coordinator
  only. Use `isolation: "worktree"` only for refactors of shared files: every worktree rebuilds
  `.lake`.
- **Serialized heavy builds.** At most one heavy Lean build at a time across all agents. Never let
  two agents run `lake build` on overlapping stale dependencies.
- **The coordinator verifies reports.** A sub-agent report is not evidence. Before integrating,
  grep every cited declaration (one Phase 5 report cited declarations that did not exist), read
  the statements, reconcile definitions and hypotheses, build the affected modules and check
  `#print axioms`.

Do not delegate a trivial task, a tightly coupled proof step, or work whose coordination cost
exceeds the likely gain.

## Resource rules (laptop)

- **Memory budget (4 November 2026): at most 12 GB of Lean memory in use at a time.** A heavy
  module builds alone and may use up to 12 GB. Heavy means a certificate check (names with
  Check, Cert, Kam, Kron, Adm, Chain, Ball, Cover, Weighted) or any module known to peak above
  3 GB. Up to 3 light modules may build at once while their total stays within the budget. Source
  size does not predict memory: `Design/KamTorusAWeightedCheck` (7.7 KB) peaks at 9.05 GB. The
  default build must stay within about 60 CPU-minutes and an on-demand top module within 240.
- **Never let `lake build Top` rebuild many stale dependencies at once.** It starts every stale
  dependency in parallel; 14 certificate modules at once nearly exhausted memory. Find the stale
  frontier with `lake build --no-build <Top>` (the listed modules have up-to-date dependencies),
  build each with its own `lake build <M>` within the budget above, and repeat until nothing is
  stale. Check free memory first (`grep MemAvailable /proc/meminfo` on Linux/WSL,
  `memory_pressure` on macOS) and wait if it cannot hold the next job's expected peak.
- **The task server** (`theory_server`, skill `plasmalean-ensure-theory-server`) holds about
  9.3 GB resident while it runs (about 7 GB of it reclaimable memory-mapped `.olean` files). Count
  it against the budget: beside it, at most one or two light builds; stop it
  (`scripts/theory_server/stop_server.sh`) before a heavy module or the axiom check. Only one
  server, and only one evolutionary search, at a time.
- Heavy numerics (KAM families, ballooning searches, Chebyshev families) and first builds of large
  certificates go to the **workstation** (`Workstation.md`, `scripts/workstation/run.sh`, task
  scripts in `scripts/workstation/tasks/`). Its job is to find *smaller* certificates; results
  return through `plasmalean-workstation-update`.

## Proof policy

No `sorry`, `admit`, `axiom`, `native_decide` or unsafe proof anywhere. New code uses **no
`decide` of any kind**: concrete checks are short tactic proofs or explicit proof terms
(`kernel_fact`, `bool_cert`, `eval_cert`/`fiv_cert`, the Kronecker and family certificates, or a
new predicate in the SubsetSum pattern), as in `plasmalean-lean-proofs`. Remaining
`decide +kernel` lines are legacy under Phase 16. Generators validate every emitted bound in exact
arithmetic before writing Lean.

## Run one work unit

1. Verify the dependency status of the item and choose one coherent outcome.
2. Route to the method:
   - `plasmalean-discover-theory`: an open mathematical gap (conjecture, proof, counterexample),
     with `plasmalean-reasoning-loop` (through `plasmalean-try-to-prove` or
     `plasmalean-explore-mathematics`) for a structured proof attempt or conjecture search on one
     claim;
   - `plasmalean-formalize-theory`: a complete sourced theorem or proof to put in Lean;
   - `plasmalean-audit-domain`: model and specification risk, kernel changes, claim review;
   - `plasmalean-certify-numerics`: a numerical candidate to turn into a certificate;
   - `plasmalean-design-stellarator`: a stellarator candidate, its gates and composed certificates;
   - `plasmalean-model-materials`: coils, walls, blanket and other engineering constraints;
   - `plasmalean-lean-proofs`: whenever Lean is written;
   - `plasmalean-workstation-update`: integrating workstation runs;
   - `plasmalean-add-note`: recording a result, failure, source or decision as a registered note;
   - `plasmalean-modify-notes`: changing what notes say (in place only for notes with no
     implementation; method or patch notes otherwise);
   - `plasmalean-update-notes-from`: the same, driven by given theory source files.
3. Develop, test or formalize the result. Failed approaches and counterexamples are outputs:
   record the barrier they establish. If the expected statement cannot be stated or proved,
   turns out false, has only a degenerate instance, or holds by construction, suspect an upstream
   error (a Swiss-watch failure): record it at once as a finding against the upstream
   definition, law or contract clause in `notes/implementation-plan.md` (RG.4), and route it to
   `plasmalean-audit-domain`, rather than filing it only as open work. (On 1 November progress
   work recorded C2's chart form as "unsatisfiable" and its only instance as "vacuous" but filed
   both as open work; the audit named the defect on 23 November.)
4. Compile and audit Lean output in proportion to the claim, within the resource rules. Record
   exact declaration names, assumptions and whether the module is default-build or on-demand;
   otherwise leave the status below verified.
5. Update the affected notes, the registries in `notes/implementation-plan.md` (and a dated log
   entry in §13), including newly ready dependants, and do this also after a failure. After a
   run, follow the reporting protocol of `notes/domain-libraries.md` (progress report, slideshow,
   README summary, `node scripts/generate_handbook.mjs`, `node scripts/check_site.mjs`).
6. **Update the slides and commit and push after every stage of progress**: refresh
   `progress/slideshow.json` (and the progress report when the stage is substantive), regenerate
   and check the site, then commit with explicitly staged paths and `git push`. In `keep working`
   mode do this at each completed stage, not only at the end of the session. Workstation results
   are merged and pushed by `plasmalean-workstation-update`.

Re-run the relevant strict audit after any change to the kernel, a foundational definition, a law
instance, a certificate soundness theorem or a top-level claim. Existing code is in scope.

## Select autonomous work

Choose among items whose established prerequisites are compiled. Prefer, by project value rather
than mechanically:

- a prerequisite that unlocks several important notes or questions;
- a validity gap on the path to an active goal (an open audit finding, a supplied reduction);
- an inexpensive counterexample test for a risky conjecture, with
  `plasmalean-examples-counterexamples`;
- a lean-ready theorem that advances the verified frontier (theory before one-off certificates);
- a research note likely to make a blocked question precise.

Keep G-1 and G-2 both moving, and keep theory and design interleaved: a design gate that needs new
mathematics becomes a question and a note, not an ever-larger computation. Re-planning trigger
(plan §6): an approach that failed twice is downgraded or turned into an obstruction study.

**Notes are always registered.** Every file in `notes/theory/` has an `N-*` ID, a template metadata
table, a row in RG.3 and a line in `notes/theory/README.md`; sub-agents must not create unregistered
note files. Running logs of a multi-step build either get an ID (Kind: status log) or go in the
plan's §13 log. When updating a note, rewrite its metadata and claims to the current state instead
of only appending dated sections. Use the skill `plasmalean-add-note` for the procedure (triggers:
"add a note", "make a note", "record this"). **Implemented notes keep their content:** a note that
is wholly or partially implemented in Lean gets only bookkeeping edits; changes of method, target,
statement or plan go into new method or patch notes (skill `plasmalean-modify-notes`, triggers
"modify notes", "add notes").

Create auxiliary notes or questions when discovery requires them, but do not silently replace a
top-level goal or make a materially new commitment (a new kernel law, a large disk or CPU budget).
Stop autonomous mode when no useful item is ready, a user decision is needed, authority or
external input is missing, or the user pauses it.

## Report and hand off

After each work unit, distinguish compiled results (default build or on-demand), complete but
unformalized arguments, conjectures, numerical observations and barriers. Report a compiled
conditional theorem as conditional, naming the hypotheses not yet proved for the intended objects,
and report Swiss-watch failures as findings against the upstream object. In interactive mode, ask
what to work on next and offer a short set of ready notes, goals or questions plus free discussion.
In autonomous mode, give a concise progress update, name the next selected item and continue.
Never describe the real device as confined or stable because a conditional theorem compiles.
