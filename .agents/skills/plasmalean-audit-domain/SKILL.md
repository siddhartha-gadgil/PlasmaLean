---
name: plasmalean-audit-domain
description: Strictly audit the PlasmaLean domain kernel, its physical assumptions, sanity checks and the claims built on them, old code as well as new. Use on `start`, when opening an unfamiliar checkout, choosing a model, reviewing a stability or confinement claim, changing foundational definitions, or deciding what research can soundly feed later formalization.
---

# Audit the PlasmaLean domain

## Establish the actual state

Work from the selected PlasmaLean checkout. Read `AGENTS.md` if present, `lean-toolchain`,
`lakefile.toml`, `notes/domain-libraries.md`, `notes/formalization/00-model-contracts.md`, the
"Research graph" part of `notes/implementation-plan.md` (registries and the strict-audit table),
the applicable topic and research notes, and the relevant Lean files. Treat website text, planning
notes, proof sketches and papers as unverified inputs until matching compiled declarations exist.
(The source snapshot used for the original guides, commit
`466920416e97561e4669759ab4077b9a23281ebd`, contained starter code, not the advertised theory.)

Record the checkout commit and dependency versions. Search pinned Mathlib
(`.lake/packages/mathlib`) and any installed TauCeti sources with `rg` before proposing new
infrastructure. Check compatibility before adding a dependency; do not change the toolchain merely
to make a proof easier.

**Do not grandfather previous code.** Compilation is necessary but is not a semantic audit, and the
age or apparent stability of a declaration is not evidence that its statement matches the intended
physics or mathematics. On a first audit (no audited commit in the plan), review **all** existing
kernel declarations and their sanity coverage. On later audits, review every change since the last
audited commit and all definitions, instances and theorems transitively affected by it.

## Run the strict repository audit

Prioritize the kernel (`PlasmaLean/Kernel/`: `Equilibrium`, `Slab`, `ThermalSlab`, `Transport`,
`Vacuum`, `Fusion`), then audit outward through `Sanity`, `Theory`, `Bridge`, `Certificates` and
`Design`:

1. **Full kernel inventory.** List every kernel definition, law (typeclass or structure),
   instance and exported theorem, and every contract predicate that fixes the meaning of a
   headline claim (C1–C5 in `Theory/Contract/`, `GuidingCentreBand`, `BandContract`): these are
   kernel in all but location. Map each to its source, model status, validity envelope, users
   and sanity theorems. Do not sample the kernel.
2. **Repository search.** Search the whole tree for `axiom`, `sorry`, `admit`, `native_decide`,
   any `decide` variant in new code, `unsafe`, unchecked generated facts and suspicious universal
   instances. Inspect every match in context. Track the legacy `decide +kernel` count (Phase 16)
   and opaque `kernel_fact` leaves (`scripts/audit_kernel_fact.py`).
3. **Red-team checklist** for each kernel contract: contradictory fields; empty domains;
   zero-duration or zero-parameter witnesses (zero field, zero pressure, zero density, zero
   current, `D = 0`); unguarded division, square root, log or supremum (Lean's totalized `x / 0 =
   0`); hidden classical choices; missing bounds; wrong quantifier order (`∀ parameter, ∃ state`
   versus `∃ state, ∀ parameter`); unit or normalization errors (SI versus model units, Fourier and
   flux conventions, current orientation); accidental weakening; a hypothesis equivalent to the
   conclusion inside a law bundle. Construct the witnesses explicitly with
   `plasmalean-examples-counterexamples`: an object satisfying a contract that should fail it, or
   a degenerate object that makes a law vacuous, is a finding.
4. **Statements match claims.** Check that exported theorems state the advertised model, domain,
   regularity, boundary conditions, norm, parameter range and time horizon, and whether solutions
   are constructed or supplied (for example `solovev_one_plasma_actual` supplies the transport
   solution). Trace important results back to kernel laws; do not accept a theorem merely because
   an over-strong hypothesis makes it easy.
5. **Note-to-code and code-to-note links.** Every established dependency in a note or the plan
   needs a matching named compiled declaration with compatible hypotheses; grep every cited name.
   Every advertised result (README, slides, progress) must match its declaration. Downgrade stale
   or unmatched claims.
6. **Checks run.** Build the affected modules within the laptop budget (at most 12 GB of Lean
   memory at a time: heavy modules alone, up to 3 light ones at once; stale dependencies by
   frontier, never through one `lake build Top`; skill `plasmalean-develop-theory`, resource
   rules). For a startup or full audit, run `lake build` and
   `lake env lean scripts/check_axioms.lean` when the build budget permits, and
   `scripts/check_axioms_heavy.lean` for on-demand top modules that are built. On-demand modules
   follow the workstation policy (spot-checked; `workstation/REVIEWED.md`). Record exactly what
   ran, failures, warnings and resource limitations; do not claim a check that did not run.
   Check that the root module of every `[[lean_lib]]` in `lakefile.toml` reaches the task
   executables: `theory_loop.lean` and `theory_server.lean` import `PlasmaLean.TaskHandlers` at
   the top (so building them never rebuilds the library) and list `PlasmaLean` in their
   `importModules` calls (`PlasmaLeanMeta` reaches them through `PlasmaLean`); a further library
   must be added to both `importModules` lists. Record a missing library as a finding and fix it.
7. **Swiss-watch symptoms in progress work.** Read recent progress notes and logs for symptoms
   of upstream errors found while advancing the theory: statements recorded as unprovable,
   unstatable or unsatisfiable, instances that could not be built, or definitions met only
   degenerately or by construction. Each is a finding against the upstream object even if it was
   filed as open work (C2's chart form was recorded as "unsatisfiable" and its only instance as
   "vacuous" on 1 November; the defect was named on 23 November).
8. **Audit record.** Record findings by severity, corrections, affected downstream results and
   the audited commit in the strict-audit table of `notes/implementation-plan.md`. An unresolved
   kernel finding blocks claims that depend on it.

After any kernel correction, re-run its sanity suite and re-audit all dependent public results.

## Maintain the domain architecture

1. Keep domain definitions and external model laws in a small `Kernel` layer.
2. Represent laws as predicates, structures or typeclasses with explicit fields. Pass law
   instances as hypotheses; never add a project axiom or an unproved universal instance.
3. Keep source-dependent material data and model-validity envelopes separate from mathematical
   consequences.
4. Prove sanity checks in `Sanity` and derived results in `Theory`. A new `[[lean_lib]]` must
   also be added to the task executables (`theory_loop.lean`, `theory_server.lean`; see
   `plasmalean-lean-proofs`).
5. Put coefficient decoding, interval checkers and candidate importers in `Certificates` or
   `Bridge`; keep heuristic solvers and oracles (`scripts/`) outside the trusted theorem path.

The repository has `[[lean_lib]] name = "PlasmaLean"` plus `PlasmaLeanMeta` (precompiled
untrusted `meta` builders). Add library targets only for a real dependency boundary. Provide module
documentation and docstrings for definitions and theorems; expose the public API with the module
system (`module`, `public section`, `@[expose]`).

## Audit each claim

Write its model, domain, boundary conditions, regularity, units, parameter range, perturbation
class, norm and time horizon. Classify it as:

- a definition;
- a supplied physical or empirical assumption (a law instance);
- a mathematical consequence to prove;
- a numerical observation;
- a proposed conjecture or research problem;
- a compiled theorem, with its declaration name, assumptions and build status (default or
  on-demand).

Keep equilibrium existence, field-line confinement, particle confinement, linear MHD stability,
nonlinear stability, transport and component feasibility as distinct predicates. Compose them only
through proved implications. Distinguish the domain-model kernel from Lean's logical kernel.

Check the note's dependency metadata, difficulty, barriers and readiness. If a prerequisite is not
formalized, formalize it first or keep it as an explicit conditional dependency; never promote the
dependent claim to verified. Add newly exposed gaps as `Q-*` or `N-*` entries rather than burying
them in a report.

## Challenge the inherited claims

Check the corrections in `00-model-contracts.md` and plan §1, and add new ones there. In
particular:

- Derive `B · ∇p = 0`; require compact, connected, orientable regular pressure surfaces and a
  nonvanishing tangent field before deducing torus topology. Do not infer a global foliation.
- Make Boozer coordinates a chart structure on a flux annulus with a checked Jacobian. Do not
  postulate nonsingular global angles across the magnetic axis.
- Distinguish `p = 0` from the additional condition `J = 0`.
- Treat the Garren–Boozer expansion as a source-specific compatibility result, not a universal
  impossibility theorem.
- Separate a Mercier or ballooning diagnostic from a full energy-principle certificate; name the
  supplied ballooning reduction.
- Require all-mode bounds before transferring finite-dimensional positivity to continuum
  stability.
- Treat KAM barriers and their hypotheses individually; do not claim that KAM supplies a complete
  foliation.
- Quasisymmetry of |B| is not a PDE symmetry (`quasisymmetry_not_pde_symmetry`).
- A pressure upper bound `p_thermal ≤ p_eq` is a budget, not force balance for the bounded
  pressure; an all-time bound for supplied solutions does not prove their existence.
- Positive measure in velocity space is not physical robustness unless the energy and pitch ranges
  are physically meaningful.
- Generic hazards (LeanTheory list): a global structure inferred from a local one; a degenerate case
  silently excluded or included (zero field, vanishing denominator); a necessary condition or
  diagnostic presented as sufficient; a truncated or finite-dimensional result presented as a
  statement about the continuum model; a source-specific or asymptotic result stated as universal;
  example constants from one source (reactor studies, `notes/Stellerator.md`) treated as universal
  thresholds.
- Source engineering thresholds from the chosen machine and material instead of treating example
  distances as universal constants.

## Required and risk-specific sanity checks

Sanity checks are proof challenges, and they are adversarial. Write or review them as an
independent reviewer trying to break the law: show that it is wrong, too strict or vacuous. A
check written by the author only to confirm a definition is not a challenge. When the same agent
wrote a law and its checks, have the checks reviewed adversarially by a fresh sub-agent where
possible. Aim a challenge at each new hypothesis, law or hypothesis bundle **when it is
introduced**, and keep each witness as a regression check. Treat contract predicates, which fix
what the headline claims mean (C1–C5, `GuidingCentreBand`, `BandContract`), with the same care as
kernel laws: in this project the vacuity defects that survived longest (the C1 current clause, C2's
only instance, the band form) were in contract predicates, not in the kernel.

For every new law or law bundle, prove the **sanity triad**:

- **degenerate case**: a limiting parameter where the law reduces to something elementary (zero
  field, uniform field, constant pressure, axisymmetry, zero current, zero heat source, collapsed
  uncertainty interval);
- **concrete instance**: an explicit model satisfying the law, so theorems about it are not vacuous
  (as `Sanity/BoschHaleInstance`, `Sanity/FilamentVacuum`). The instance must exercise the law. A
  point mass, a zero field, a particle at rest, an existential horizon or a free choice of the
  quantity being measured shows only satisfiability: treat such a positive fixture as a warning
  sign of vacuity, not as evidence (`quadratic_guidingCentreBand`, a Dirac birth law with fraction
  one, was the witness that the band form of C2 had no content; an alpha at rest was once the only
  non-vacuity witness of all-time alpha confinement);
- **counterexample**: an explicit object that fails the law, so the law has content (as
  `Sanity/ProbeEscape`, `Sanity/NeutralMode`).

The triad is only the baseline. For every kernel law or law bundle also require at least one
**risk-specific adversarial check** chosen from the actual hazards: singularity exclusion (the
magnetic axis, `R = 0`, vanishing `|B|`), boundary behaviour (degenerate axis, edge Dirichlet
data), symmetry or equivariance, conservation or monotonicity, dimensional scaling, parameter
endpoints, quantifier order, nonempty domains, or another independent characterization. Expect more
than one when the law has several hazards; never stop because a quota is met. **Add a compiled
regression theorem for every defect found during an audit.** Use
`plasmalean-examples-counterexamples` to find the degenerate case, instance, counterexample and
adversarial witnesses; when a needed sanity theorem is mathematically non-trivial, work it out
with `plasmalean-try-to-prove` before writing the Lean proof.

Rate vacuity by its consequences, not by whether anything has failed yet: a clause that anything
satisfies produces no downstream failure until it is used for real, so do not rate it low on that
ground. Audit fixes can introduce errors too (one 23 November fix claimed every coil field fails a
half-space condition, refuted the same day by `placedCircle_outside_meridian_zero`): support every
new or corrected claim with a compiled witness, as for any other claim. Check that every Lean name
cited in notes, the README, the slides and the website exists with the stated hypotheses (the
website once listed 14 declarations that did not exist, for 18 days).

When reviewing a claim, prove every hypothesis of a conditional theorem for the objects the claim
is about, for every case it claims to cover, or record which remain open. Hypotheses that hold
for one convenient object or a few tested cases do not support the claim. Compilation and a clean
axiom audit are not evidence of content: a theorem whose hypotheses can never hold is not
progress.

For each new definition also prove characterizing properties and a meaningful limiting case. For
each certificate format, an accepted and a rejected fixture. Diagnose inconsistent or vacuous
assumptions before proving further consequences.

## Deliver

- **Assumption ledger**: every law instance and supplied constant used by the claim, with its source
  and validity envelope.
- **Scope statement**: exactly what the compiled theorem says (model, quantifiers, norm, range,
  supplied solutions) and what it does not.
- Corrected definitions, compiled sanity and regression theorems, and the next theorem target
  (the smallest theorem that opens a useful next step).
- Updated note and goal/question dependencies, readiness and barriers.
- **Audit record** in the plan: audited commit, kernel inventory status, checks run, findings by
  severity, missing risk-specific sanity checks and downstream claims requiring re-audit.

Record unresolved physical assumptions explicitly. Never label the real device stable or confined
solely because a conditional formal theorem compiles.

## Finish the stage

After each completed stage of progress (including a recorded failure or barrier), follow the reporting
protocol in `notes/domain-libraries.md`: update the notes and plan registries, refresh
`progress/slideshow.json` (and the progress report when substantive), regenerate and check the site
(`node scripts/generate_handbook.mjs`, `node scripts/check_site.mjs`), then commit with explicitly
staged paths and `git push`.
