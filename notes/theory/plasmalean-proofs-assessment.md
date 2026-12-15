# Assessment: "Proofs for PlasmaLean: from bounce actions to thermal and interface stability" (15 December 2026)

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-220` |
| Title | Source assessment of "Proofs for PlasmaLean" (Q-37, Q-38, Q-10, N-213, Q-30(b)) |
| Kind | source assessment |
| Addresses | `Q-37`, `Q-38`, `Q-10`, `Q-30`, `Q-39`; `G-10` (C2), `G-2` (C5), `G-1` (C1), `G-4` (C3) |
| Depends on | N-72, N-217 (`MirrorSublevelAction.action_eq_of_sublevels`); N-213 (`BandSpec`, `MeetsBand`, `BandContract`, `trappedReference`); `LabelDrift.rate`, `LabelDrift.curlb_vacuum`; N-6 (`SolovevBand.dens`, `Solovev.psiT`, `SolovevAlpha.reactorField`); N-30 (`RationalStellarator.field`); N-219 (`VacuumField.rank_dense`, `QSRank.abs_rankForm_mul_norm_le_max`); N-44 (`CylinderInterfaceGap.nonaxisymmetric_floor`, `close_wall`) |
| Dependency requirement | the compiled statements named, read with their hypotheses, to compare with the source's claims |
| Produces | extraction table (46 claims, 3 scope statements); 71 explicit checks (`scripts/proofs_source/rederive.py`); analysis folder `notes/reasoning/2026-12-15-source-plasmalean-proofs/`; updates to the Q-10, Q-30, Q-37, Q-38, Q-39 rows |
| Difficulty | routine (assessment); the source's long proofs (Q-30(b), Q-37(b) multi-well) are research-level |
| Status | assessment complete: 30 claims checked (23 correct in full, 7 in their checked parts), 0 incorrect, 16 unverified |
| Lean evidence | none new; the comparisons use the compiled declarations listed under "Depends on" (default build except `VacuumField.rank_dense`, whose module `ExteriorRigidityFull` is on demand) |
| Audit evidence | not audited |
| Last updated | 15 December 2026: created |

## Provenance

- **Source:** `sources/PlasmaLean-proofs.pdf`, "Fusion / Mathematical research note. PlasmaLean /
  Proofs and limits", dated 15 December 2026, pinned to project revision `d7512b7` (the 14
  December implementation plan). 42 A4 pages: a 30-page report and a separately paginated
  12-page paper on Q-30(b). No authors named; no arXiv ID or DOI.
- **SHA-256:** `29e49df1bb05056f639bf5e1090b5785d8a1a64d80e7ef88ddc4b3b70bc76d95`.
- **Supplied by** the user on 15 December 2026. The file is untracked and was **not committed**;
  it is cited here by path and hash.
- **Read in full** (text extraction plus the rendered pages for garbled formulas). No unreadable
  parts.
- **Gaps:** the archive the report cites was not supplied. That means the Lean modules
  `MirrorSublevelInverse`, `ElectricBand` and `VoltageGraph` (namespace
  `PlasmaLean.Contract.Electric`), the interval checkers `band.py` and `qa2r_residual.py`, and the
  `heat` directory (integer knots and Arb checker). None of the claimed Lean declarations exists
  in this checkout. Nothing from the source was executed.

## Summary of the source

The report answers six project items, each in a specified model, and says plainly that no single
stellarator here satisfies all five clauses:

- **Q-37(a).** Equal one-way actions give equal sublevel lengths pointwise below the ceiling,
  with a stability estimate and a counterexample when the observed heights miss the floor.
- **Q-38.** Electric guiding-centre conservation, a Grönwall flux-excursion bound, a static
  energy-box confinement criterion, and graph feasibility of a shared Lipschitz voltage.
  Lean is claimed for these; ambipolarity is left open.
- **Q-10.** A pressure-matched steady state with a *designed* density, by an Arb-certified
  Schauder argument, with exponential stability at fixed density. It also gives a current
  obstruction (> 6.29 MA) that excludes the zero-offset Solov'ev family for the low-current
  target.
- **N-213.** A finite-time localisation (four bounces, < 21.6 mm) of a 10⁻⁸ fraction of the
  trapped reference on the rational stellarator, by interval arithmetic.
- **Q-37(b).** Analytic propagation of shallow action equality to all heights in single wells,
  and in two multi-well cases. Also:
  - a smooth current-carrying counterexample;
  - an action-to-rank obstruction combining exact action equality with the compiled
    `VacuumField.rank_dense`;
  - a regional r² lower bound for the weak-quasisymmetry residuals, with a QA2R constant.
- **Q-30(b).** A family of bent tubes with a pressure jump, a surface current of about 10 MA at
  reactor scale and a close passive wall, with a period-uniform ideal energy gap.

## Extraction table

The full table (49 rows with locators, kinds, hypotheses, relevance and verdicts), the source
study and the stress tests are in
[`notes/reasoning/2026-12-15-source-plasmalean-proofs/02_literature_review.md`](../reasoning/2026-12-15-source-plasmalean-proofs/02_literature_review.md).
Condensed by section:

| Section (pages) | Claims | Kind | Checked here | Verdict |
| --- | --- | --- | --- | --- |
| Q-37(a) (pp. 2–3) | pointwise recovery; velocity-integral identity; analytic version; ceiling and floor counterexamples; stability 4√2ε/(π√δ); Hölder rate ε^{2α/(2α+1)} | Lean elsewhere + complete proofs | semicircle identity, kernel masses, exponent, layer cake, Beta integral, counterexample formula | correct; Lean unverified |
| Q-38 (pp. 4–6) | K + qV conserved; ψ̇ unchanged for Φ(ψ); resonance example; `flux_excursion`; `ReferenceArcs`/`MeetsOn`/`FluxBand`; `fluxBand_of_energy_boxes`; `slope_feasible_iff`; smoothing | Lean elsewhere + complete proofs | energy identity (symbolic), resonance, comparison ODE, cycle criterion by hand | correct where checked; definitions and Lean unverified |
| Q-10 (pp. 7–12) | pressure-equality existence with designed n; bounds on T*(0), n, power; attraction e^{−0.00085t}; relative energy e^{−0.0017t}; global existence; similarity r = √(2/3); current obstruction | computer-assisted + complete proofs + sketch | edge-pressure numbers, U′ = Φ′/T, rate arithmetic, scalings, Δ*Ψ = 3AR²/L², all current constants | arithmetic correct; Arb certificates unverified |
| N-213 (pp. 13–17) | field matches `RationalStellarator.field (1/4)`; covered mass > 4.6·10⁻¹⁰; four reversals; diameter < 21.6 mm; `BandContract` for the stated spec | computer-assisted + proofs | potential vs `Hnum`, mass arithmetic | checked parts correct; orbit certificate unverified |
| Q-37(b) (pp. 18–30) | analytic single well; nondegenerate expansions; multi-well; action-to-rank obstruction; smooth realisation; regional weak-QS bound; degenerate wells; peak section; QA2R δ ≥ 5·10⁻¹⁵ r² | complete proofs + one computer-assisted bound | I₀ formula and recurrence, c_β identity, monotonicity constant, c* constant, mollifier moments, QA2R arithmetic chain | checked parts correct; long arguments unverified |
| Q-30(b) paper (pp. 1–12) | Theorem 1 (bent tubes, jump, wall, 2δW ≥ (s²/160)‖η‖²); Lemma 1 (local KAM); sheet current; cylinder bound without special functions; local minimum s²/640; small-height L² gap | complete proofs | jump identity, frequency, current and cap numbers, Dirichlet test integrals, wall budget, one algebraic identity | checked parts correct; main theorem unverified |

## Checks

`scripts/proofs_source/rederive.py` re-derives the explicit content: 71 checks, all pass. The
output and the examples checked against project definitions are in
[`02_examples.md`](../reasoning/2026-12-15-source-plasmalean-proofs/02_examples.md). Highlights:

- the source's potential equals `RationalStellarator.field (1/4)` term by term;
- for the Lean `Solovev.psiT`, Δ*Ψ = 3AR²/L², hence I = 3|A|V/(2πμ₀L²); this is 10.63 MA at
  the reference size, and the general bound exceeds 6.29 MA;
- `SolovevBand.dens` cannot meet the zero-offset pressure at the edge (< 12 kPa against
  > 38 kPa), so the source's Q-10 answer **changes the posed problem** (the density becomes a
  design variable);
- the Dirichlet test functions r^M and 1 give exactly the reciprocals in the hypotheses `hp` and
  `hn` of `CylinderInterfaceGap.nonaxisymmetric_floor`.

## Comparison with the project

- **No contradiction** with a compiled declaration. The source's conventions (single-passage
  action J = ∫√(2(h − B)₊) dμ, `BandSpec` fields, the rational field, the Solov'ev constants,
  `IotaOnTorus`) match the code at `d7512b7`.
- **Q-37(a).** This is the converse of `MirrorSublevelAction.action_eq_of_sublevels`, in a
  stronger pointwise form than the a.e. statement of the Q-37 row. The velocity-coordinate proof
  needs only Fubini and dominated convergence, both in Mathlib. It is **lean-ready** here,
  whether or not the external module is obtained.
- **Q-38.** The definitions extend `BandSpec`/`BandContract` with a flux potential; the source
  states `Band ⇔ BandContract` for constant voltage. `slope_feasible_iff` is pure order theory
  on ℝ and lean-ready.
- **Q-10.** The source answers a modified question: equality with a designed density and zero
  offset. Its current obstruction shows that every member of the zero-offset Solov'ev family
  meeting the fuel and temperature floors carries > 6.29 MA, so this route to Q-10 conflicts
  with C1. This agrees with the existing scope statement of N-6 (axisymmetric, tokamak-like).
- **N-213.** The first claimed positive instance of `BandContract` on a project field, for a
  population of relative mass about 10⁻⁸ and a horizon of 2–3 bounces. It is not a physical C2
  result (the source says so). Formalizing it would need a kernel-checked replacement of the Arb
  boxes (24 960 main boxes), comparable to the existing interval certificates.
- **Q-37(b).** Analyticity rules out strict shallow-only omnigeneity in single wells, which
  qualifies N-217's reading of Helander et al. §3. Their construction needs non-analytic or
  multi-well data, and the smooth realisation (claim 38) carries current. The action-to-rank
  obstruction uses `VacuumField.rank_dense` exactly as compiled. The regional residual bound is
  a ball version of `QSRank.abs_rankForm_mul_norm_le_max`, close to `QSBallEstimate` (Remark
  [ball] of N-219).
- **Q-30(b).** A mathematical answer in a specific family: the period-uniform transfer that Q-30
  (b) asked for. It comes with a surface current of about 10 MA at reactor scale, and with no
  effective aspect ratio and no global evolution. The cylinder section supplies elementary
  justifications of the two multiplier hypotheses of the compiled Q-30(a) chain.

## Techniques

Listed per result in the analysis folder. Reusable ones:

- adding a velocity coordinate to turn an Abel transform into a ramp;
- analytic continuation across singular heights by matching log and fractional-power
  coefficients;
- action equality → rank ≤ 2 → `rank_dense` (local obstruction plus density);
- the longest-path potential for Lipschitz feasibility;
- the substitution n = d/T, which builds the pressure constraint into the unknown;
- variational test functions in place of Bessel multipliers.

No registry gap was found.

## Verdict

- **Q-37(a):** correct and short. The pointwise converse with a stability estimate is ready to
  formalize here.
- **Q-38:** correct where checked. It gives a useful static framework for an electric C2 test,
  but the Lean is unavailable and ambipolarity is open.
- **Q-10:** the existence claim rests on an unsupplied Arb certificate and changes the problem
  (designed density). The current obstruction is correct, elementary and important: the
  zero-offset Solov'ev route cannot meet C1.
- **N-213:** plausible, unverified computer-assisted instance of `BandContract` for a negligible
  population. Mathematically interesting, physically not a C2 result.
- **Q-37(b):** careful analytic arguments. The checked identities are correct. The main
  consequence is that exact shallow-only action omnigeneity needs non-analyticity or current,
  and cannot fill volume in an exterior vacuum.
- **Q-30(b):** a substantial unverified proof that answers Q-30(b) in a model family with a
  large sheet current. Its cylinder section is directly useful for the compiled Q-30(a) chain.

## Changes to the graph

- New note N-220 (this note) and the analysis folder.
- RG.2 rows updated:
  - Q-37: (a) pointwise converse and stability estimate, lean-ready; (b) analytic single-well
    answer and the action-to-rank obstruction, unverified;
  - Q-38: the source's framework and external Lean, unverified;
  - Q-10: modified answer, and the current obstruction for the zero-offset family;
  - Q-30: (b) source theorem with sheet current, unverified; (a) elementary multiplier bounds;
  - Q-39: the N-213 instance does not address it.
- Pointers added in N-6, N-44, N-72, N-213, N-217 and N-219 (bookkeeping only; all are
  implemented notes).
- No audit item: no defect in a compiled definition was found.
- Ready next choices:
  - `plasmalean-try-to-prove` (formalize) the Q-37(a) pointwise converse;
  - the Q-10 current obstruction as a Lean lemma on `Solovev.psiT`;
  - the Dirichlet multiplier bounds discharging `hp`, `hn` in the 1-D form;
  - `VoltageGraph.slope_feasible_iff`;
  - `plasmalean-explore-mathematics` on whether the Q-30(b) family can be modified to lower the
    sheet current.
