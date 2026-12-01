# What caught the mistakes: proof challenges, small kernel and swiss-watch verification in practice, 30 November 2026

| Item | Value |
| --- | --- |
| Question | To what extent did the LeanTheory mechanisms (proof challenges, a small kernel, swiss-watch verification) catch mistakes in practice, and where did formalization in Lean reveal mathematical mistakes? |
| Sources | `git log` (10 October – 28 November 2026); the nine audit records in `notes/audit/`; `notes/implementation-plan.md` (§1 corrections, RG.4, dated logs); `notes/formalization/00-model-contracts.md`; the research notes in `notes/theory/`; `PlasmaLean/Sanity/`; the ten Claude Code session transcripts of the laptop and five Codex sessions |
| Method | three independent read-only reviews (git history and audits; notes; transcripts), merged by the lead; then two further reviews of swiss-watch evidence under the intent criterion (below). The cited commits, quotes and Lean declarations were checked to exist |
| Classification by intent | **Audit:** the error was found by work whose goal was to catch errors (review, red-teaming, witnesses written to test a definition). **Swiss-watch:** the error surfaced while trying to advance the theory or design: proving the next theorem, stating the next definition, instantiating on the real candidate, building a certificate, planning the next step. It counts whether the failure was a compile error, an unprovable or false expected statement, a downstream result or definition that could not be stated, an impossible instance or composition, a check refusing data, or a later result contradicting an earlier claim |
| Caveat | the session transcripts are laptop coordination sessions (status, builds, audits, source assessments). Most Lean development ran on the workstation, so development-time episodes are known only through commits, notes and audit records |
| Repository state | `b49b380` (26 November 2026) for the first review; `3b378a02` (28 November 2026) for the swiss-watch review |
| Revised | 1 December 2026: swiss-watch reassessed with the broad, intent-based notion (Appendices D and E); the summary, the kernel and swiss-watch sections and the conclusion updated |

## Summary

About 50 distinct cases were found where something was wrong and later corrected. **No compiled
theorem was ever false:** all nine audits report no false or vacuous exported theorem. The errors
were in definitions, contract clauses, plans and prose: definitions that were too strict or
vacuous, clauses that could be met trivially, routes that could not work, and prose that
overstated what Lean proved. Most survived between a few hours and 10 days; the website's invented
declarations survived 18 days and the vacuity of C2 more than three weeks.

| Who found it, and while doing what | Cases | Verdict |
| --- | --- | --- |
| **Swiss-watch** (advancing the theory or design) | ~25 (about 17 fully, 8 mixed with audit or untrusted numerics) | the largest source; catches over-strict or unstatable definitions, impossible routes and false generated data |
| **Audit** (independent agents looking for errors, confirmed with a compiled witness) | ~17 | the only mechanism that reliably caught vacuity and overclaims |
| Checks outside Lean on sources (sympy, literature), and the user | ~7 | source assessments; one external review |
| A sanity theorem already written by the author raised the alarm | 0 clear cases | see "Proof challenges" |

Within swiss-watch, the failure took these forms: an expected statement was unprovable or false
(e.g. the M1 window with constant τ_E, γ₂); a downstream definition or result could not be stated
or a hypothesis could not be discharged (AC-1, the ψ > 0 chart, N-215, N-216); a planned instance
or design step was impossible (the kernel axis law, `PoloidalAngle`, `no_flowFieldG`, chart-form
C2, Q-31, the narrow action bracket, N-214); a Lean check refused generated data (Mu3, the
`eval_cert` builder); a later result contradicted an earlier claim (80 × 64, κ, the helical
equilibrium, Landreman family 1).

## Proof challenges: decisive when adversarial, weak when routine

Routine, author-written sanity theorems never raised an alarm, and several gave false confidence:

- `quadratic_guidingCentreBand` was added as a verified positive fixture of the band form of C2;
  it is the witness that the clause had no content (AW-H3, 25 November).
- The only non-vacuity witness of "3.5 MeV alphas confined forever" was an alpha at rest (MA-M2).
- The differential-form sanity checks of 16 November were circular (AD-M2).
- `landau_not_symplectic` could not detect the sign error in the magnetic form (AV-H1).

Adversarial proof challenges were the decisive tool of the audits: an independent auditor
constructs a witness that a definition should reject, and Lean accepts it. Examples:
`netToroidalCurrent_pinch` (the C1 current clause was vacuous, AR-H1), `inconsistentPlasma_physical`
(the plasma law accepted a contradictory composition, F-1) and the Dirac-mass witness of AW-H3.
Afterwards they become the regression locks (`uniform_plus_sign_fails`, `dirac_not_admissible`, …).
The value lies in who writes the challenge and with what intent, not in the presence of a sanity
triad.

## Small kernel: held up; the errors lived one layer above it

Three kernel changes, all found quickly, two of them by swiss-watch:

- **Transport law too strong** (`9d1460c` → `e647fdb`, 20 October, same day): `D ≥ D_min > 0` and a
  Neumann axis condition fail for ψ ∝ r², where D(0) = 0 and the axis is an outflow boundary. The
  first real-geometry instance (M2) could not be built. Swiss-watch.
- **Diffusivity independent of temperature (K2)** (finding `29ccd0f`, change `86772fa`, 20 October):
  with a fixed χ "every ignited configuration runs away" and a two-sided band forces Q ≲ 6, so the
  planned "one consistent plasma" could not be stated; the kernel gained `D(ψ,T)`. Swiss-watch;
  the kernel was too narrow rather than wrong.
- **Plasma composition** (F-1, fixed in `2a59520`, 30 October): fuel fraction 1 with Z_eff = 2
  counted as physical. Found by the strict kernel audit after 10 days; no numbers changed.

The defects lived mostly in the contract predicates (C1, C2, the band form), which define the
meaning of the project's claims just as much as the kernel does, but were not treated as kernel
until audits caught them. **Lesson: contract predicates are de facto kernel and need the same
small-and-inspected treatment.**

## Swiss-watch verification: the largest source of catches, weakest on vacuity, failing at escalation

Under the intent criterion swiss-watch caught about 25 errors (Appendices D and E), against about
6 under the narrow reading of the first review. Representative cases:

- **Impossible instance.** The kernel axis law (first real geometry). `PoloidalAngle` about a fixed
  circle: the audit rated it low (AR-L4, 14:01 on 31 October); the N-33 design study found the
  torus hypothesis "cannot be met as defined" the same afternoon (`f17dd18`), fixed in `151d0f8`.
  `no_flowFieldG`: the KAM interface could not represent the target field (`b1faabc`). Chart-form
  C2: N-34 found `BoozerModelOf` "**unsatisfiable** for this field on any open region" containing a
  resonant surface (1 November), which moved C2 to approximate charts and then to the band form.
- **Unstatable result, undischargeable hypothesis.** AC-1: planning C2 for the actual candidate
  showed C2 was "a statement about an arbitrary `F : BoozerField`" (`c159a5e`, fixed `5fb47ac`).
  MA-M1 (mixed): the audit raised supplied orbits; the existence work (`dd543df`) found the ψ > 0
  chart hypothesis cannot be discharged near the axis (`Dpsi_gt_psiStart`, `band_empty_Tav`).
  N-215 (`59f0555`, 26 November): label gradients "need the opposite inequality, which no Step
  record contains", correcting N-214's "routine".
- **Unprovable or false expected statement.** The M1 burn window with constant τ_E fails at the
  top (`m1_constant_tau_runaway`). The oracle constant γ₂ = 0.3646 could not be used and was refuted
  (`dkOmegaA_not_split_high`; true value 0.364559).
- **Check refused data.** The Mu3 emitter turned 1629/10⁴ into 1623/10⁴; the Lean check failed
  (`b0ecc27`), fixed with exact validation of every emitted bound (`9f20af1`). The `eval_cert`
  builder produced an ill-typed term the kernel rejected (fixed `2d620d2`).
- **Contradicted claim or plan.** "80 × 64 suffices" compared the sup error, not the weighted norm
  the KAM step needs (96 × 80). The helical equilibrium is Mercier-unstable (`29ccd0f`), undercutting
  the core barrier. The narrow action bracket cannot reach the quarter turn (N-190, N-195). N-214
  (`f7ba74b`): "the local sector certificate cannot be the basis of a thermal C2 band", with a
  horizon of about 10⁻⁹ s, contradicting N-210's reading of the sector as C2 evidence.

**Vacuity.** A vacuous clause does not jam while nothing uses it; it jams only when one tries to use
it for the real candidate. That eventually happened: N-216 stage 5 (`3153d3b`, 28 November),
instantiating `BandContract` on QA2R, found the fraction is 1 "by construction" and the real label
result "is not expressible in the band form", showing that the N-213 fix of AW-H3 was itself
insufficient and leading to the acceptance rule of `3b378a0`.

**Escalation, not detection, was the weak point.** Swiss-watch signals of vacuity appeared before
the audits but were filed as open work, not as defects of the upstream clause:

- AV-M7: on 1 November N-34 recorded the chart form "unsatisfiable" and the AC-1 fix log recorded
  "Field-level C2 instance so far: ∇φ (vacuous, ι = 0)". The clause defect was named only by the
  audit of 23 November.
- AW-H3: N-125 (`1514c0e`, 02:41 on 25 November) noted that the band instance "works at every
  regular vacuum seed", a few hours before the audit named the band form vacuous; nobody escalated.

**Caveat on mechanism.** Several swiss-watch catches first appeared in untrusted float screens or
estimators (merging wells, κ, K2, 80 × 64, N-214) and were then hardened by exact arithmetic or
Lean. They count as swiss-watch by intent; by method they are numerical. About half of the cases
are plan- or scope-level: a route, candidate or definition could not serve, rather than a stated
claim being false.

## Where formalization revealed mathematical mistakes

Caught at first contact with Lean, before reaching a theorem statement (most of these are also
swiss-watch by intent, since the formalization was progress work):

- Relative-entropy dissipation identity of a colleague's note: false for non-constant T*
  (`old_identity_false`, exact counterexample); gate E6 restated. (Inspection plus sympy first.)
- "The available-energy kernel vanishes for opposite signs": refuted by
  `availableEnergyKernel_pos_of_opposite_signs`.
- Landreman family-1 extraction: the axis is not planar (`axis_nonplanar`); equation locators wrong.
- The planned helical equilibrium is Mercier-unstable (`HelicalMercier`).
- The planned route to finite pressure (Q-31) fails at a certified point of Dommaschk torus A.
- The near-QA alpha band method cannot reach the claimed time (`Dpsi_gt_psiStart`, `band_empty_Tav`).
- Merging mirror wells make the action jump (`launch_action_can_be_discontinuous`), which forced
  the "launch-connected first well" definitions.

Caught by inspection and then confirmed in Lean: "|B|² subharmonic rules out an interior minimum"
(it rules out a maximum; `exists_vacuum_strict_interior_min`) and "flux degree > 0" (the bundle on
a flux torus is flat; `magneticTwoForm_flux_surface`).

## Failures and limits

- **Errors survived audits.** C2's only field instance was vacuous for more than three weeks across
  two audits (AV-M7); AC-1 and AR-L4 were underrated; the band form passed the 23 November audit,
  and its 25 November fix (N-213) was still insufficient (N-216).
- **Audits introduced errors.** One fix claimed every coil field fails a half-space condition; a
  compiled counterexample (`placedCircle_outside_meridian_zero`) refuted it the same day. Another
  restatement overclaimed a time bound (AR-M5, AR-M6).
- **Documentation drifted furthest.** The website listed 14 Lean declarations that did not exist,
  for 18 days (docs audit, 30 October).
- **Evidence outside the repository.** The headline C2 results of 23–25 November rested on
  generated modules outside the repository (AW-H1, AW-H2) until they were committed and replayed
  on 25 November.
- **The user's role:** an external review the user brought in caught "one consistent plasma"
  (`4df1bb7`); otherwise the user triggered the audits.

## Conclusion

Both mechanisms mattered, for different errors. **Swiss-watch verification, in the broad sense,
found the most errors:** pushing the theory forward repeatedly exposed definitions that were too
strict or could not host the next object, routes that could not work, and false generated data,
usually within a day. **Adversarial audits with compiled witnesses were the only reliable defence
against vacuity and overclaims**, which do not obstruct progress until someone tries to use the
clause for real. Lean refuted informal mathematics cleanly at first contact. The weak link was
escalation: progress work saw the symptoms of vacuity (an unsatisfiable chart form, an instance
that works at every seed, a result not expressible in the band form) weeks or hours before an
audit named the defect.

Recommendations:
- treat contract predicates as kernel;
- when a progress step finds that something cannot be stated, cannot be discharged, has only a
  degenerate instance, or holds "by construction", record it immediately as a finding against the
  upstream object, not as open work;
- require each sanity "instance" to be checked adversarially for vacuity (a positive fixture with
  a point mass, a zero field, an existential horizon or a free choice of the quantity being
  measured is a warning sign);
- compose each new clause with the actual candidate early, since that is where swiss-watch bites.

---


*Appendices A–C are the first review (30 November). Their class (c) uses the narrow notion of swiss-watch (a downstream compile or instance failure); Appendices D and E reclassify the cases by intent.*

# Appendix A. Git history and audit records


Read-only study of `git log` (492 commits, 10 Oct – 26 Nov 2026), the nine audit records in
`notes/audit/`, `notes/implementation-plan.md` (§1 corrections, RG.4 strict-audit section, dated
logs), `notes/formalization/00-model-contracts.md`, theory notes and `PlasmaLean/Sanity/`.

Detection classes:
(a) proof challenge or sanity theorem; (b) audit or inspection with no failing proof;
(c) swiss-watch, where a downstream proof, build or instantiation failed or was impossible;
(d) formalizing an informal claim showed it false or missing a hypothesis;
(e) certified or exact computation overturned untrusted numerics; (f) a human or user-supplied
external review; (g) unclear or other.

Caveat: commit bodies are short. The reasons for detection come from the audit records and the
dated plan and note logs. Dates come from `git log -S` where it was feasible.

---

### A. Errors in definitions (kernel, contract, model)

### A1. Kernel transport law too strong: `D ≥ Dmin > 0` plus a Neumann axis condition. Class (c)
- **What:** `Kernel/Transport` `TransportLaws` required a positive diffusivity floor and the axis
  condition ∂ψT = 0. With ψ ∝ r² (D = χ⟨|∇ψ|²⟩) one has D(0) = 0. The axis is then a Fichera
  outflow boundary where no condition may be prescribed, so the law excluded the physical case.
- **Detected:** the Phase 2 log ("Findings that change the plan") says the M2 barrier instance on
  a real flux geometry could not be built: "The kernel's D ≥ D_min > 0 is incompatible with
  ψ ∝ r² coordinates". The domain error surfaced when a downstream instance was impossible.
- **Fix:** `e647fdb0` (20 Oct) adds `AxisKind` (regular or degenerate), D ≥ 0 and D(0) = 0 for a
  degenerate axis. The change is recorded in the kernel docstring as "Kernel change (2026-10-20)".
- **Lifetime/impact:** introduced `9d1460c7`, fixed `e647fdb0`, both on 20 Oct (same day). This
  was a kernel law, but nothing downstream had used the bad instance yet.

### A2. `PhysicalPlasma` accepted an inconsistent composition (F-1). Class (b), with an (a) witness
- **What:** the kernel law did not link Z_eff to the fuel fraction and ion ratio. Fuel fraction 1
  with Z_eff = 2 was "physical", which overstates alpha heating. `m2Plasma` had never been shown
  carbon-consistent.
- **Detected:** the strict kernel audit (`2026-10-30-kernel-audit.md`) inspected the declaration
  by hand and built the counterexample `inconsistentPlasma_physical` in `Sanity/AuditFusion`.
- **Fix:** `2a595206` (30 Oct). The law gains `QuasineutralComposition`, and the counterexample
  becomes `inconsistentPlasma_not_physical`. No numeric result changed.
- **Lifetime:** 20 Oct (`9d1460c7`) to 30 Oct, 10 days. Theorems used the law, but the fixed
  instances turned out consistent.

### A3. Clause C1's current condition was vacuous (AR-H1). C1 fixed the handedness (AR-M1). Class (b), audit fixture
- **What:** `SurfaceData.Spans` constrained only the edges of the spanning section. A degenerate
  "pinch" section gives zero net current for every field. The headline "Landreman family 2 proved
  to fail C1" (`03e49c0`) was therefore unjustified: the Lean theorem assumed the coordinate
  section, and another section of the same loop gives I = 0. Separately, `ι ≥ ι_min > 0` excluded
  left-handed fields such as the Dommaschk target (ι ≈ −0.22).
- **Detected:** the refresh audit of 31 Oct (`fc82e6b`). The reviewer read the definition and
  compiled the regression `pinch_spans` / `netToroidalCurrent_pinch` in
  `Sanity/AuditRefreshContract`. The "should fail" fixture (family 2 fails C1) held only for a
  chosen section, so it did not test the clause.
- **Fix:** `1aaab9e` (31 Oct). The clause becomes the Ampère circulation around each poloidal
  loop, with Stokes for regular sections (`SectionStokes`) and the condition |ι| ≥ ι_min; family 2
  fails C1 again.
- **Lifetime:** about 1 day. The README, slides and `00-model-contracts` had made the claim.

### A4. `PoloidalAngle` used one fixed reference point (AR-L4). Class (b) raised it, (c) escalated it
- **What:** the angle was measured about a fixed (R₀, z₀). The Dommaschk target's axis wanders
  more than its minor radius, so no surface of that field could satisfy `IotaOnTorus`.
- **Detected:** the audit of 31 Oct listed it as **low** (parametrisation independence not proved;
  the fixed circle "excludes strongly shaped tori"). The same day the N-33 design study for the
  Dommaschk KAM certificate (`f17dd18`) found that the torus hypothesis of
  `candidate_currentFreeTransform` "cannot be met as defined" and raised it to a **blocker**.
- **Fix:** `151d0f8` (31 Oct). A continuous 2π-periodic reference curve, fixtures
  `wander_poloidalAngle` and `wander_not_poloidalAngle_const`, and the tokamak exclusion re-proved.
- **Lifetime:** 1 day (since `03e49c0`). The audit underrated it; the attempted use exposed it.

### A5. Clause C2 was not tied to the physical field (AC-1). Class (c) by composition planning, partly (b)
- **What:** `OmnigeneityContract F c κ` quantified over an arbitrary `BoozerField F`.
  `constField_omnigeneityContract` showed that any candidate satisfies it through an unrelated F.
- **Detected:** design note N-34 (`c159a5e`, §5.1 "Contract gap"), while planning the C2 route
  for the Dommaschk candidate, that is, while composing C1 and C2 on one real field. The 31 Oct
  audit had seen only the weaker AR-L5 (low: "C1 and C2 concern different objects, no common
  witness").
- **Fix:** `5fb47ac` (1 Nov) requires a proved `BoozerChart` / `BoozerModelOf` of the field.
- **Lifetime:** 30 Oct to 1 Nov. It survived one audit as a low finding.

### A6. Clause C2 had only a vacuous field instance (AV-M7) and `BoozerChart` does not pin ι (AV-M8). Class (b). Still open
- **What:** the only proved `OmnigeneityContract` is for the purely toroidal field with ι = 0,
  where no trapped bounce exists, so it holds vacuously. That field also fails C1. ι in C2 is
  defined only modulo integers and is not tied to the ι of C1.
- **Detected:** the refresh audit of 23 Nov (`0a58eea`), more than three weeks after C2 entered
  Lean. It survived the 31 Oct audit (which raised the related AR-M3 non-vacuity issue for near-QA
  instances) and the AC-1 fix. Open at the 25 Nov audit.

### A7. The band form of C2 (`GuidingCentreBand`) is satisfied by a Dirac point mass (AW-H3). Class (b); the sanity fixture was the vacuous witness
- **What:** in `Theory/Contract/TrappedBirthBand` (defined `fe4c12f0`, 23 Nov) the birth measure,
  support, fraction, horizon (∃ T > 0) and excursion are all free.
  `Sanity/TrappedBirthBand.quadratic_guidingCentreBand` (Dirac measure, fraction 1, any horizon)
  meets it. So do the design-layer `DommaschkCommonLittlejohnTime.BandAt` and
  `VacuumLittlejohnCompact.compact_guidingCentreBand`, from local existence alone. The notes, the
  README and progress reports counted these instances ("positive covered fraction") as C2 progress.
- **Detected:** the refresh audit of 25 Nov (`a8be27e`), by reading the definition. The positive
  fixture had been **added by the 23 Nov annulus audit commit** (`ad416f9`, "verify a trapped-band
  fixture") as evidence for the definition. One audit therefore treated the vacuity witness as a
  sanity success, and the next audit used the same theorem as the regression for the defect.
- **Fix (partial):** `81b8227` (25 Nov), `BandSpec`/`BandContract` with fixed inputs (N-213) and
  regressions for AW-H3, AW-M3 and AW-M4. Strengthening the clause itself is open (a user decision).
- **Lifetime:** 2 days. Progress claims depended on it.

### A8. Form predicates: Beltrami without regularity (AD-M1), circular sanity checks (AD-M2), free γ (AD-M4). Class (b)
- **What:** `IsBeltramiOn` and `FormBeltramiOn` used the totalised `fderiv`, so a kinked field was
  "Beltrami with λ = 0" at the kink. Every `VacuumForm` and `FormForceBalance` sanity check went
  through the dictionary under test, so a shared convention error would have passed (AD-M2).
  `FormSymmetricFlux` was always satisfiable with γ := −ι_K ω. AD-H1: a module doc claimed
  fixtures that did not exist.
- **Detected and fixed:** forms audit `63fa5f5` (16 Nov), the same day as `1e5d4f34`. The
  definitions changed, and 29 independent regressions are in `Sanity/AuditForms`.

### A9. Model-level vacuity and existence gaps (MA-M1, MA-M2, MA-L2–L9). Class (b), then (d)
- **MA-M2:** the headline "3.5 MeV alphas confined for all time" (`reactor_alpha_confined`,
  `e647fdb0`, 20 Oct) quantified over Lorentz orbits. Non-vacuity was shown only by an **alpha at
  rest**, so the sanity witness was too weak, and no 3.5 MeV orbit was constructed. Found by the
  model audit (`f6b500b`, 30 Oct). Fixed the same day by an ODE global-existence theorem
  (`reactor_alpha_born_confined`, `reactor_alpha_confined_nonvacuous_35MeV`). 10 days.
- **MA-M1:** near-QA "passing alphas held 0.19 s" assumed supplied `BoozerGCOrbitOn` orbits.
  Existence was provable only on r₀/285000 s for the original birth class. Lean then proved that
  the band method cannot reach further (`Dpsi_gt_psiStart`, `band_empty_Tav`), which is class
  (d). It is partly open. The restatement written in response itself overclaimed ("≈ 1.5 μs near
  the axis", "proved obstructions"); the next audit fixed this (AR-M5, AR-M6).
- **MA-L2–L9:** totalisation and junk cases (motionless Littlejohn orbits, G = 0, no sign
  constraints on Mercier data, `ModeStable` without force balance, and so on). These are recorded
  with regression theorems, and only MA-L6 led to a restatement (`stable_all_modes_equilibrium`).

### A10. `FlowFieldG` interface could not represent the target. Class (c)
- **What:** design note N-33 §2.4 claimed that the flux primitive needs no dφ-component. In fact
  B_z has a φ-mean c₀ = −0.0239.
- **Detected:** while instantiating the generalised KAM interface for the Dommaschk field
  (`b1faabc7`, 31 Oct). Lean proved `no_flowFieldG`: no instance exists without that component.
- **Fix:** the interface gains `Pcp`. The rational field takes `Pcp = 0`, and all `KamFlow*G`
  modules build unchanged. This is a clean swiss-watch case.

---

### B. False mathematical claims in notes (before or around formalization)

### B1. "|B|² subharmonic rules out an interior *minimum*" (backwards). Class (b), confirmed by Lean
In the user-written or earlier notes (PDE roadmap §2.2, microturbulence §4). Flagged in plan §1
when the plan was written (`163715a4`, 20 Oct, Claude reviewing the notes before formalization).
Lean: `VacuumField.not_strict_local_max_normSq` and the counterexample
`exists_vacuum_strict_interior_min` (Phase 1, `9d1460c7`). Notes only.

### B2. "flux_degree > 0" (holomorphic note) and "holonomy encodes ι". Class (b), with (f) and (d)
The 2-form vanishes on flux surfaces, so the bundle is flat. Flagged in §1 (20 Oct). The 26 Oct
external GPT review supplied by the user asked for a "sign audit" of the holonomy note, and
`4df1bb7` fixed the period signs. Lean: `magneticTwoForm_flux_surface` (`2fc3c40`, 26 Oct). The
holonomy↔ι idea is marked refuted in N-3. The note was written about 18 Oct (`66938f19`).

### B3. Relative-entropy dissipation identity false for non-constant T*. Class (d)
BKM note §3.1. Flagged "unchecked" in §1 (20 Oct). The Phase 1 log says it is false. Refuted in
Lean with an exact counterexample (T* = 1 + x², T = 1 + x): `old_identity_false`,
`old_rate_identity_false`; corrected identity `relEnt_pointwise_identity` (`7d90add`, 30 Oct).
Notes only, but it blocked gate E6.

### B4. Available-energy integrand "vanishes for opposite signs". Class (d)
Microturbulence note. False: the integrand is ≥ ω*² > 0. Lean:
`availableEnergyKernel_pos_of_opposite_signs` (20 Oct). Notes only.

### B5. Helical equilibrium as the G1+G2 rung. Class (d)
`HelicalMercier` (`29ccd0f`, Phase 4, 20 Oct) proved that the helical equilibrium used for the
Phase 3 core barrier is Mercier-unstable. The Solov'ev family became the primary rung. This was a
design assumption, not a stated claim.

### B6. Quasisymmetry treated as a PDE symmetry, and refuted contract sketches. Class (b), then (d)
`FutakiObstructionCertificate` and `CommutedWallClearanceCertificate` were flagged as vacuous in
§1. The "QS is a PDE symmetry" claim was refuted by the counterexample
`quasisymmetry_not_pde_symmetry` (`2fc3c40`). The sketches were fenced as REFUTED (N-18
Milestone F) and never entered the library.

---

### C. Untrusted numerics overturned by exact or certified computation (class e)

### C1. Diophantine constant γ₂ = 0.3646 from the oracle
Refuted in Lean (`dkOmegaA_not_split_high`; the true value is 0.364559 at k = 8). γ₂ = 0.3645 was
used instead (`0408276`, 31 Oct). No damage: it was caught before use.

### C2. κ values 2× optimistic (mode-truncated oracle "Lean-form δ") and "80×64 suffices"
The certified N-34 computation found the true sup of ∂_{φ_B}|B| is 0.0090, not 0.0051
(`c159a5e`). For "80×64 suffices", N-31 had compared the sup error rather than the weighted norm
the certificate needs (`e0278ce`, 1 Nov). Corrections to notes only.

### C3. Generator bug: false bound emitted into `Mu3Adm`. Class (c)/(e): the Lean gate on generated certificates
`lam_emit_kam.py` substituted literals sequentially, turning az0 = 1629/10⁴ into 1623/10⁴. The
Lean kernel check failed on the workstation (`b0ecc27`, `BHM 5 + EHM 5 ≤ 1623/10000` did not
reduce to true). Fixed in `9f20af1` (25 Oct) with a one-pass substitution plus
`validate.py`, which re-checks every emitted bound in exact arithmetic. No damage, which is the
intended design: generators are untrusted and the kernel is the gate.

### C4. (Not an error; an honest negative result)
The coil-KAM stage-2 certificate was labelled "sound but vacuous" (`40170ba`): a residual of about
10⁹ against the 10⁻³⁰ needed. It was reported as a failed certificate, not as a result.

---

### D. Documentation and claims (overclaims, invented content)

### D1. Invented Lean declarations on the website. Class (b)
The Rosetta-stone page had 14 `lean_decl` entries, none existing, called "exact Lean 4
specifications". The kernel-audit page described four nonexistent kernel modules, and two arXiv
cards were mischaracterised. Present from `1c60b91d` (12 Oct) until the docs audit
(`6437b36`/`d3cf942`, 30 Oct): **18 days**. Agents writing the site had invented them.

### D2. README overclaims found by the repository audit's headline trace (M-1 to M-3). Class (b)
- v∥ of both signs over the whole B₀R₀ interval (`a3fbb90`, 21 Oct). Proved only for v∥ > 0, or
  at the design B₀R₀. Lasted 9 days.
- "All-mode" screw-pinch stability: proved for m ≠ 0, with Newcomb's reduced form supplied.
- "6 GB target met": contradicted by a 6.17 GB peak. Fixed in `0eb0d56` (30 Oct).

### D3. "One consistent plasma." Class (f): an external AI review supplied by the user
README from Phase 5 (`86772fa9`, 20 Oct): the transport solution was supplied and the pressure
only bounded. Changed to "one field with a pressure-budget band" in `4df1bb7` (26 Oct), after
the user brought in the GPT review (`8076c380`, `61804540`). Lasted 6 days.

### D4. Magnetic symplectic form sign and direction mislabelled (AV-H1). Class (b)
Docstrings, N-48 and the Rosetta page called Ω + qπ*ω_B "the magnetic form". In the convention
used it is Ω − qπ*ω_B. The proved identities were correct. Introduced `89fce5e6` and fixed
`0a58eea`, both 23 Nov. The sign is pinned by `magneticForm_lorentzForceField` and the rejected
fixture `uniform_plus_sign_fails`, which is a good example of a regression fixture written after
an audit.

### D5. Error introduced by an audit fix: "every coil field fails the meridian half-space". Class (b), with an (a) witness
In resolving AV-M1, the 23 Nov audit wrote a false universal claim. The same-day annulus audit
(`ad416f9`) refuted it with `placedCircle_outside_meridian_zero` and
`unitCoil_vacuum_meridian_zero`. Documentation only.

### D6. "Grad's conjecture remains open" on the Rosetta page. Class (b)
Written 16 Nov (`ccbdb9d0`), although N-28 (30 Oct) records the September 2026 disproof. Caught
the same day during the Issan source assessment (`a12cab0`). The project's notes contradicted
each other.

### D7. Smaller documentation errors
- AR-M2 to AR-M8: `OmnigenousOn` is stronger than standard omnigeneity, QA-obstruction prose
  overclaimed, and "not weakly QS" lacked its hypotheses.
- AV-M1/M2: "automatic for vacuum fields".
- AV-M11: README overclaims. AW-M1, AW-M9, AW-M13: slide title "controls particle motion for times
  of order ε⁻²".
- AK-3: N-32 called a form anti-self-dual when, for the given orientation, it is self-dual.
All class (b), prose only.

### D8. Evidence and trust infrastructure. Class (b)
- M-4: the heavy axiom script printed but never failed.
- AV-L2: the tooling's `assess` gate rejected only `sorryAx`.
- AV-L4: the axiom-script header overstated coverage.
- AW-H1/H2: the headline QA2R C2 claims rested on script-generated modules in git-ignored caches
  and on `/tmp` inputs. Resolved by committing 43,435, later 55,818, modules with a cold replay
  and an axiom audit.
None were mathematical errors, but each left a gap through which an unsound claim could pass
unnoticed.

### D9. Resource measurement
The default build peak was recorded as 5.5 GB; the true peak was 8.8 GB (Phase 11, 25 Oct). Found
by re-measuring. Class (g).

---

### E. Counts by primary detection class (about 30 cases)

| Class | Count | Cases |
| --- | --- | --- |
| (a) a pre-existing sanity theorem or fixture failed, or a should-fail instance passed, and this alerted someone | **0 clear** | — |
| (b) audit or inspection | **about 17** | A2, A3, A6, A7, A8, A9, B1, B2, B6, D1, D2, D4, D5, D6, D7, D8, AR-L4's first raising |
| (c) swiss-watch (downstream instance or proof impossible, or build failed) | **5** | A1, A4 (escalation), A5, A10, C3 |
| (d) formalization refuted an informal claim | **4** | B3, B4, B5, plus the MA-M1 band limits |
| (e) certified numerics overturned untrusted numerics | **2–3** | C1, C2, C3 (joint with c) |
| (f) a human, or an external review the user brought in | **1–2** | D3, part of B2 |
| (g) other | 1 | D9 |

Sanity theorems were used heavily as **instruments of audits** (A2, A3, A5, A7, D4, D5): once a
reviewer suspected a defect, a compiled counterexample made it undeniable and pinned it as a
regression. No case was found where an existing sanity theorem failed to compile and thereby
raised the alarm.

### F. Where the mechanisms failed or misled

1. **Sanity fixtures as vacuous witnesses.** `quadratic_guidingCentreBand` (A7) was added as a
   positive check and was the vacuity witness. MA-M2's non-vacuity used an alpha at rest. In AD-M2
   the sanity checks were circular. In A3 the "family 2 fails C1" negative fixture held only for
   one chosen section. A fixture that type-checks shows that a definition is satisfiable, not that
   it is meaningful.
2. **Errors that survived audits.**
   - AV-M7: C2 vacuous from 30 Oct to 23 Nov, through the 31 Oct audit and the AC-1 fix.
   - AC-1: rated low (AR-L5) by the 31 Oct audit.
   - AR-L4: rated low and found to be a blocker the same day.
   - AW-H3: passed the 23 Nov annulus audit, which added the fixture.
   - The 14 invented declarations on the Rosetta page survived until the first docs audit.
3. **Audits introducing errors:** D5 (the coil half-space claim) and the MA-M1 restatement
   (AR-M5/M6).
4. **Swiss-watch is limited by composition.** Clauses C1 and C2 were separately satisfiable, with
   no common witness, for weeks. A vacuous clause produces no failure until someone tries to
   compose it with a real candidate (A4, A5) or an auditor reads it (A3, A6, A7).
5. **Open at the end of the period:** AW-H3 (the clause itself), AV-M7, AV-M8, MA-M1 (partly), and
   the AW-M* evidence items.

### G. Judgment

- **Audits did most of the catching.** These are adversarial reading of definitions and claims by
  fresh agents (b), with sanity and counterexample theorems as the way to confirm and pin each
  finding. About 17 of 30 cases, including every high-severity definition defect (AR-H1, F-1,
  AV-M7, AW-H3, AD-M1, MA-M2). The kernel was small and stable (only two kernel changes: A1 and
  A2), and its strict audit found one medium finding. Most defects lived in the layers above it:
  contract clauses, model predicates, docs.
- **Swiss-watch mattered at the contract–design interface.** Attempts to instantiate the contract
  on the actual Dommaschk field exposed A4, A5 and A10 within a day of the relevant definitions.
  The transport-kernel axis condition was exposed by the first real geometry (A1). The Lean
  kernel as the gate on generated certificates caught a generator bug with zero damage (C3).
- **Formalization as a truth test (d)** reliably killed false informal identities and claims in
  notes (B3, B4) before they reached theorem statements.
- **Proof challenges as a detector (a)** contributed little on their own. Weak or circular
  fixtures sometimes gave false confidence (A7, MA-M2, AD-M2).
- **Damage was mostly to claims, not theorems.** No audit found a false exported theorem; every
  audit record says so. What was wrong were definitions that made theorems vacuous, and prose or
  README claims that overstated the theorems. Such errors typically lived 0–10 days. The worst
  survivors were docs fabrications (18 days) and C2's vacuity (more than 3 weeks, partly still
  open).

# Appendix B. Research notes


Read-only survey of `notes/` (theory, audit, formalization, reasoning, plan log) and git history, 30 Nov 2026.
Detection classes: (a) proof challenge / sanity theorem; (b) audit or inspection; (c) swiss-watch (a downstream
step failed and exposed an upstream error); (d) Lean formalization of an informal argument revealed falsity or a
missing hypothesis; (e) certified numerics overturned untrusted numerics; (f) independent check outside Lean
(sympy, floats, literature); (g) user; (h) unclear. Primary class first, secondary in brackets.

### A. Starting notes (colleague and AI notes imported 10–20 Oct; corrected 20–26 Oct)

The plan has a section "1. Corrections to the notes (do these first; formalizing them as written would be unsound)"
(`notes/implementation-plan.md` ~l.720). Each correction was paired with a Lean sanity theorem or counterexample.

1. **Subharmonic |B|² read backwards.** PDE roadmap §2.2 and microturbulence §4 said subharmonicity rules out an
   interior *minimum* of |B|. It rules out an interior *maximum*; min-B vacuum fields exist. Found by inspection
   (|x|² counterexample), then Lean `exists_vacuum_strict_interior_min`, `not_strict_local_max_normSq`
   (N-1 `toroidal-min-b-obstruction.md`, Phase 2 commit a390962, 2026-10-20). Class **b [a]**. Impact: the min-B
   obstruction was re-derived from the curvature identity (`closed_axis_not_minB`). Nothing had depended on it yet.
2. **Relative-entropy dissipation identity (BKM note §3.1, "another vamsi note", 10-20) false for non-constant
   T\*.** Exact sympy counterexample (`/tmp/lanea/cex.py`), corrected identity with a cross term, a source term and
   a boundary term; dissipation only for constant T\* or a restricted steady regime. Later Lean `old_identity_false`
   and the corrected identity (commit 7d90add, 10-30). N-2 `relative-entropy-dissipation.md`. Class **f [a]**.
   Impact: gate E6 was restated. The thermal-entropy route lost generality.
3. **Holomorphic bundle on a flux torus.** "flux_degree > 0", "h⁰ = m·deg" were wrong: ω_B restricted to a flux
   surface vanishes, so the bundle is flat (degree 0). The contract `holomorphicSectionDim := m * flux_degree` was
   true by definition. Lean `magneticTwoForm_flux_surface`. N-21 `holomorphic-bundles-kym-wick-rotations.md`
   (contracts fenced "REFUTED, not implemented"). Class **b [a]**. Impact: the whole T10 track was re-targeted.
4. **Holonomy ↔ ι.** The flat bundle's holonomy encodes the fluxes, not ι (second correction, 24 Oct). Period signs
   were fixed later by an audit (4df1bb7). N-3 `flux-surface-holonomy.md`. Class **b**.
5. **Vacuous kernel contracts.** `CommutedWallClearanceCertificate` (an inequality between six reals tied to no
   PDE) and `FutakiObstructionCertificate` (correct but empty). Fenced as refuted. Neither was implemented
   (N-18 §7.2, N-21 §3.2). Class **b**.
6. **BKM: helically symmetric MHD "globally regular"; QS treated as a PDE symmetry; Riccati law used as a
   theorem.** Lean counterexample `quasisymmetry_not_pde_symmetry`; only the conditional Riccati comparison was
   kept (commit 2fc3c40, 10-26). N-19. Class **a [b]**.
7. **Available-energy kernel "vanishes for opposite signs" was false.** Lean
   `availableEnergyKernel_pos_of_opposite_signs` came out of the exact zero-set characterization
   (`availableEnergyKernel_eq_zero_iff_between`). N-20 `microturbulence-and-available-energy.md` l.82,
   2026-10-20. Class **a/d**. Low impact.
8. **Starting claims, model contracts.** Eleven "refinements" in `formalization/00-model-contracts.md` §"Corrections
   to the starting notes", for example: nested tori do not follow from force balance; p = 0 is not vacuum; Garren–Boozer
   is not a general impossibility; a discrete eigenvalue does not give a lower bound; KAM does not fill the volume.
   Class **b (f)**.

### B. Formalization finds a wrong extraction or a missing hypothesis

9. **Landreman family 1 mis-extracted** (N-5 `finite-beta-stellarator.md` l.197, 2026-10-20). The note said the
   axis was planar (the ellipse) and gave the wrong equation locators. The F1 formalization (`LandremanEquilibrium.lean`,
   `axis_nonplanar`) showed the axis has constant radius √(1−ε²) and that the ellipse is an ordinary field line.
   "Statements below that say otherwise are superseded by the Lean file." Class **d**. Impact: definitions of the
   plasma region Ω_δ. It was caught before downstream use.
10. **"Flux primitive needs no dφ-component" for the Dommaschk target** (N-33 `dommaschk-kam-certificate.md` §2.4,
    corrected l.657, 2026-10-31). The claim had been "checked on the data". When the field was instantiated
    in the generalized KAM interface, Lean proved `no_flowFieldG`: φ-mean of B_z is c₀ = −0.0239, so no instance
    without dφ exists. Interface `FlowFieldG` gained `Pcp`. Class **d [c]**. Impact: the interface changed. Downstream
    modules rebuilt unchanged.
11. **N-55: the source's sufficient pressure-interface condition (N-42 source §7, method N-44) cannot hold on
    torus A.** Lean certifies a point where every admissible Z has II(Y,Z) > 0
    (`exactTorusA_field_normalDerivative_obstruction`, 2026-11-23). N-42 had rated the source "30 correct,
    0 incorrect". The condition is correct but unsatisfiable for the actual target. Class **d/e**. Impact: the C3
    pressure-step route is closed for A. N-210 lists it as "fails on part of torus A".
12. **MA-M1/MA-M2 (model audit, 10-30).** Near-QA alpha theorems (`alpha_trapped_reactorQA_averaged`,
    `reference_kick_osc`) quantified over supplied Boozer orbits with no existence proof, and excluded axis-crossing
    orbits by hypothesis, which risked vacuity. The existence work that followed proved orbits only for a band, or for
    ≈1.5 μs near the axis, with Lean "obstructions" (`Dpsi_gt_psiStart`, `band_empty_Tav`). AR-M5/M6 later relabelled
    these as limits of the method. Class **b → d**. Impact: G-6 claims restated. README/slides changed.

### C. Certificate pipelines: the kernel or a downstream step refuses

13. **Mu3 emitter bug (2026-10-25).** `lam_emit_kam.py` substituted template literals in sequence and turned
    az0 = 1629/10⁴ into 1623/10⁴, a *false* bound in `Mu3Adm`. The workstation Lean check failed ("Adm bound false:
    az0 inconsistent with emitted ball data", commits 687915c, b0ecc279). Fixed with a one-pass regex and an exact
    validator `validate.py`. Class **c (kernel refused false data)**. Impact: no false theorem. Policy: every
    emitted bound is validated in exact arithmetic.
14. **Pitch cell [1/8,3/16] workstation run "node invalid".** A uniform majorant g was impossible for λ₁ > 0.157,
    which was an artifact of the bound and not of the field. Fixed with per-node majorants. Class **c**. A Mu4 cell
    later failed KAM smallness (2.64), an honest negative.
15. **Oracle Diophantine constant γ₂ = 0.3646 refuted** by the rejected fixture `dkOmegaA_not_split_high`. The true
    value is 0.364559 at k = 8 (N-33 l.632, commit 0408276, 10-31). Class **e** (exact Lean arithmetic against a
    float oracle). Impact: γ₂ = 0.3645 is used. Small.
16. **"80 × 64 suffices" (N-31 §26–27) was wrong.** It compared the sup flow error with e₀ instead of the weighted
    norm ‖E‖_r the KAM step needs. Found while building the exact constant chain for Lean (`kamflow-g-status.md`
    l.406, commit e0278ce, 11-01). Margin with 80 × 64: 0.84. Class **c [e]**. Impact: the certification resolution
    became 96 × 80. The torus data was regenerated.
17. **N-31 κ figures about 2× optimistic** (mode truncation at |m|,|n| ≤ 8). Found by the N-34 design with the true sup
    of ∂_{φ_B}|B| (0.0090 vs 0.0051), 11-01. Class **f/e**. The spectral defect was unaffected.
18. **Insufficient-bound negatives (swiss-watch on quantitative budgets).** `crude_amplitude_exceeds_window`,
    `conserved_quantity_insufficient` (N-17), and `CoilKamCert` giving ≈10⁹ against ≈10⁻³⁰ needed (N-16). These
    are downstream budgets exposing weak upstream estimates, recorded as compiled negatives. Class **c**.

### D. Dommaschk mirror-well and action campaign (23–26 Nov)

19. **The 128-phase screen missed a change of mirror well** (N-54 `dommaschk-mirror-screen.md`, 11-23). At 128 launch
    phases the action residual was < 1.4×10⁻⁹. Near α = 2.8108 and 0.36725 a local maximum crosses the mirror height.
    On refinement the turning point jumps ≈0.09 rad and the prescribed action falls in a gap between bounce
    classes. The branch was retired. It was detected by *float refinement* (untrusted), not by certification. The
    phenomenon was then made a Lean proof challenge in N-59 (`dommaschk-phase-faces.md`): merging wells give a jump
    ≥ 1/2 in the launch-connected action with continuous |B|, and a second example has infinite bounce time. This
    forced the "launch-connected first well, strict caps, transverse first mirrors" definitions used after that.
    Class **f → a**.
20. **N-73 counterexample** `two_thresholds_miss_action`: equal sublevel lengths at two thresholds do not fix the
    action. This motivated the mesh correction. Class **a**.
21. **The narrow phase-zero radial bracket (0.470–0.478) misses the target at the quarter-turn** (N-190, 11-25).
    Seven directed-arithmetic cells give action > j\* + 3/2000 on the whole strip near φ = π/2, so a fixed
    full-period chart on that strip is impossible. Lean checked coverage and margins conditionally. N-195/N-204
    then Lean-certified the opposite-inner obstruction unconditionally: 320 signed row pairs and 15,360 panels,
    action > target + 0.0003; campaign closed on 11-26 (commits 47c645b, 8ae555c). Class **e [c]**. Impact: the
    full-period plan moved to the wide strip or to phase-dependent faces (N-212). Ambiguity: N-60 had already put the
    π/2 root at 0.456–0.464. The local data foreshadowed the obstruction, and no note had claimed the narrow strip
    worked at every phase. This is a refuted *plan* rather than a refuted claim. Certified arithmetic also failed on
    looser tiles here ("lost positivity of a Jacobian denominator", "missed the threshold"), so the margins needed
    finer tiles.
22. **The band form of C2 was satisfiable without confinement** (AW-H3, refresh audit 11-25). `GuidingCentreBand`
    is met by a Dirac birth measure with an existential horizon (Lean fixture `quadratic_guidingCentreBand`). The
    notes N-125, N-150, N-154 and N-160, the README and progress had presented "positive covered fraction" and
    "common Littlejohn time" as C2 progress for about two days. Patch N-213 (`BandSpec.Admissible`, regressions
    `dirac_not_admissible`, `mirror_not_meetsBand`). Class **b [a]**. This was caught late. N-210 now says
    "field-line statements only".
23. **AW-H1/H2:** the headline QA2R C2 declarations were generated outside the repository, not axiom-audited and not
    reproducible. 119 of 161 new notes were affected. Fixed by the 43,435-module in-repo replay (11-25/26).
    Class **b**. This was a provenance gap, not a mathematical error.

### E. Contracts, prose and documentation (audits)

24. **AR-H1 (10-31): the C1 current clause was vacuous.** A degenerate spanning section gives zero current for every
    field (`pinch_spans`, `netToroidalCurrent_pinch`, `currentFreeTransform_of_tori`). The negative theorem
    "Landreman family 2 fails C1" was true as stated but did not show failure of C1. Fixed with Ampère circulation and
    `SectionStokes`. "Family 2 fails C1 again" (1aaab9e). Class **b [a]**. Impact: slides and contracts retracted the
    claim, then re-proved it. The claim stood for one day.
25. **AV-M7:** C2 had only a vacuous instance (toroidal field, ι = 0, no trapped bounce). **AC-1:** C2 was not tied
    to the physical field (Boozer model). Class **b**. Impact: C2 claims were withheld.
26. **AV-H1 (11-23): sign and direction of the magnetic symplectic form** reversed in docstrings, N-48 and the
    Rosetta page. The compiled identity was correct. The regression `uniform_plus_sign_fails` pins the sign. N-48 also
    corrected its own HYM-lift sign in the fit table and the statement of its global existence hypotheses (l.346,
    l.735). Class **b [a]**.
27. **Annulus audit (11-23).** "Every coil-generated field fails the meridian half-space hypothesis" was refuted by a
    Lean counterexample: a loop centred at (−2,0,0). Class **b [a]**.
28. **N-32 colleague brief: the ASD lift was stated without an orientation.** The N-36 kinetic/coil brief's sanity
    check B.5 and sympy checks 11–12 (∗₄ from the Levi-Civita symbol) caught it. Patch N-37 (11-03/04). Class **f**.
    It had no Lean impact then.
29. **Rosetta page said Grad's conjecture is open.** It was disproved in Sept 2026 (N-28). The error was noticed while
    assessing Issan et al. (N-47, 11-16). An earlier AR-M8 found the Grad headline omitted ι ≡ 2. Class **f/b**.
30. **Docs audit (10-30): invented Lean declarations and paths presented as real**, two mischaracterized arXiv
    cards, "machine-checked confinement certificate" overclaims, Garren–Boozer "cannot hold to all orders". Class
    **b**. These were outside Lean's reach and were caught late, after about 10 days of the website.
31. **README/plan overclaims:** M-1 (v∥ sign over the B₀R₀ range), M-2 and the plan "Correction" (6 GB target "holds
    everywhere", actual peak 8.8 GB), screw-pinch "all-mode", AR-M4 (QA obstruction "impossible / needs non-planar
    axis", first order only), AR-M6 ("proved obstructions" were limits of the method), AR-M7 ("not weakly QS"
    without hypotheses), AR-L6, AV-M11, AV-L4. Class **b**. In every case the Lean statement was right and the
    prose overstated it.
32. **N-46 Sullivan assessment:** corrected the same day from four to five properties (C5) at the user's request.
    Class **g**.

### F. Float against float (untrusted numerics corrected by more numerics)

33. N-9 symmetry pitfall: a naive stellarator-symmetric basis gave I ≈ s²+z², which contradicted the exact √3 tilted
    ellipses (the symmetry is σ(x,y,z) = (y,x,−z)). Also a degenerate normalization pitfall. Class **f**.
34. dommaschk-qa optimizer runs: the selected start failed the high-resolution check (inner surface on ι = 3/8), the
    high-ι window failed, and there was a re-rank fix. Class **f**.
35. N-42 S-19/S-20: the all-mode window "needs the close wall"; a float stress test showed instability by b/a = 1.1.
    Source assessments N-36 (22/50 correct, 0 incorrect), N-42 (30/35, 0 incorrect) and N-47 (12/20, 0 incorrect)
    found *no* incorrect source claims. They found missing hypotheses and conventions. Class **f**.

### Counts (primary class, 35 cases)

| Class | Count | Cases |
| --- | ---: | --- |
| (a) proof challenge / sanity theorem | 4 | 6, 7, 20, (19 second half) |
| (b) audit / inspection | 16 | 1, 3, 4, 5, 8, 12, 22, 23, 24, 25, 26, 27, 29, 30, 31 (+ part of 12) |
| (c) swiss-watch | 4 | 13, 14, 16, 18 |
| (d) Lean formalization | 3 | 9, 10, 11 |
| (e) certified vs untrusted numerics | 2 | 15, 21 (17 partly) |
| (f) independent outside-Lean check | 7 | 2, 17, 19, 28, 33, 34, 35 |
| (g) user | 1 | 32 |
| (h) unclear | 0 | |

As a secondary mechanism, a compiled Lean counterexample or regression accompanies about 12 of the (b) and (f) cases.
The project rule "each correction gets a sanity theorem or a counterexample in Lean" was followed.

### Judgment

- The adversarial audit (lane E) is the main error finder. It almost always pairs a finding with a compiled
  fixture, so (a) works as the *confirmation and regression* mechanism rather than the discoverer.
- Lean-specific detection, (c)+(d)+(e) and the a-discoveries, is real but concentrated in two places. One is
  first contact with a formal interface (Landreman axis, dφ-component, available-energy zero set). The other is
  certificate pipelines, where the kernel refused a false emitted bound (Mu3) or an oracle constant (γ₂), and where
  exact budgets exposed a wrong norm (80 × 64). This is the swiss-watch effect, and it prevented false theorems.
- No compiled theorem was ever false. Every audit says "no false or vacuous exported theorem". The errors that
  survived were *vacuity* (C1 current clause, C2 instance, band form, supplied orbits) and *prose overstating Lean*.
  Lean does not catch either. Only audits with fixtures did, sometimes late: the band form after about 2 days and
  many notes, the docs after about 10 days.
- Certified numerics overturning float screens: there are few clean cases (γ₂; N-190/N-195 for a plan). The
  well-merger at 128 phases was caught by float refinement. Certification then hardened the definitions. The
  quarter-turn obstruction was arguably visible in N-60's own local data.
- Source assessments found no outright false source claims. Their value was hypotheses (close wall, orientation) and
  inapplicability to the actual target (N-55, found by Lean).

# Appendix C. Session transcripts


Sources read (streamed with python; compact extracts in `scratchpad/tx/`):

| Transcript | Dates | What it is |
|---|---|---|
| 6bd52fb6 | 4 Nov | status; "update notes from" the Kinetic/Coil brief; serial rebuild of 53+ stale modules |
| 94d5c602 | 17–19 Nov | importing LeanTheory skills, task server, evolutionary framework; note N-41 |
| 4187d722 (current) | 20–30 Nov | source assessment (20 Nov); tauceti merge and caches (23 Nov); progress summary (24 Nov); build check plus **full refresh audit with 6 subagent reviewers** (25 Nov); BandSpec patch N-213; slides and disk cleanup (26 Nov) |
| 4187d722/subagents/* | 25 Nov | 6 adversarial read-only auditors (AW-* findings) |
| 3ea72475, 46914303, 5fd028a5, 746fb874, 7a53ea43, 8eab9666, d527a8d2 | 10–20 Nov | short "work status" or merge sessions; no development |
| Codex 2026-10-11, 10-18, 10-28, 11-01, 11-03 | Oct–3 Nov | docs/site edits, LeanTheory skill design (10-28/29), two status reports quoting audit records |

**Main caveat.** These transcripts are laptop **coordination** sessions: status, builds, audits, note
updates, slides. The actual Lean development (about 490 commits, mostly done on the workstation or in
other agent sessions) is **not** in them. So the transcripts give direct evidence for audit-driven
catches. For catches made during development they give only second-hand evidence, through quoted
audit records and progress summaries. There is almost no direct evidence of "swiss-watch" failures
(a downstream compile failure exposing an upstream error), because no development session is present.

### Episodes (strongest first)

Classes: (a) proof challenge or sanity theorem; (b) audit or inspection; (c) swiss-watch;
(d) formalization revealed a falsity or missing hypothesis; (e) certified versus untrusted numerics;
(f) independent non-Lean check; (g) user; (h) coordinator checking an agent's report.

### E1. The band form of C2 is vacuous (AW-G1 and AW-G2, high): (b) + (a) + (h)
- **Where:** 4187d722 L1842–1862, 25 Nov 02:40. Found by the geometry/contract subagent a6f60d9ed9e435d97.
- **Quote:** "the C2 band form accepts a single-orbit 'population' … Witness (proved in the library):
  `quadratic_guidingCentreBand`. It takes ν = dirac mirrorBirth … fraction = 1."
- **What was wrong:** `GuidingCentreBand` (Theory/Contract/TrappedBirthBand.lean) let the prover choose
  the birth measure (a Dirac mass was allowed), the support, the fraction, and an existential horizon
  `∃ T > 0`. Local existence near any regular mirror birth was therefore enough to satisfy it. The
  Dommaschk instance (`BandAt` in DommaschkCommonLittlejohnTime) used it exactly that way.
- **What revealed it:** an independent audit. The witness was already in the library's own sanity
  file, but it had been written as a positive fixture and nobody read it as a vacuity signal until
  the audit. The coordinator re-read the code before accepting the finding: "Two contract-level
  findings from the geometry reviewer are serious, so I'll check them in the code myself" (L1853).
- **Outcome:** fixed the same day.
  - New `Theory/Contract/BandSpec.lean`: fixed inputs (`ν ≪ volume`, support with nonempty
    interior, `minFraction`, horizon), plus `MeetsBand` and `BandContract`.
  - Regressions in `Sanity/BandSpec.lean`: `dirac_not_admissible`, `quadratic_fixture_not_admissible`,
    and `mirror_not_meetsBand` (the old fixture field has divergence 2x₀, so it violates Gauss's law).
  - Patch note N-213, commit `81b8227`.
  - README, slides and N-210 now say that the band instances lack content.
  - The user prompted the fix by asking "Explain 'strengthened with fixed inputs'", then "draft the
    patch note and Lean change, keeping numbers symbolic".

### E2. Headline C2 results were not in the repository (AW-H1 and AW-H2, high): (h) + (b)
- **Where:** 4187d722 L1759, 25 Nov 02:33. The coordinator found it before any reviewer reported.
- **Quote:** "The two headline declarations cited in N-210 are not in the repository; they come from
  scripts."
- **Details:**
  - The notes reviewer (af18ed7d…) checked 816 cited identifiers against 62,072 declarations: 549
    were found, 171 existed only in script-generated caches on the workstation, 6 were mis-namespaced
    or renamed, and 1 was absent.
  - "About 73% of the new notes rely at least partly on them."
  - The pipeline reviewer (af659707…) found that a cached `accepted.json` is reused without
    recompiling, so "byte-for-byte replays" are weak evidence.
- **Outcome:** the README, slides and notes were relabelled "workstation-generated" (commit `a8be27e`).
  By 26 Nov (L2833) the generated library `QA2RGenerated` was committed: 43,435 modules, cold-built
  in about 8.7 h, axiom-audited over about 4.97M declarations, with a `scripts/qa2r/replay.py`
  replay. "This resolves AW-H1 and AW-H2."

### E3. Wrong sign of the magnetic symplectic form (AV-H1, 23 Nov audit): (b) + (a)
- **Where:** the 23 Nov audit, seen in the transcript through the AW report (L1826: "The previous
  audit's fixes still hold: AV-H1 (`magneticForm_lorentzForceField`, `uniform_plus_sign_fails`) …")
  and through the plan excerpt.
- **What was wrong:** the proved identity was correct, but the docstrings, N-48 and the Rosetta-stone
  page called `Ω + q π*ω_B` "the magnetic form" and had source and target reversed; the correct form
  is `Ω − q π*ω_B`.
- **Why the sanity check missed it:** the existing challenge `landau_not_symplectic` "cannot detect
  the sign of the magnetic term". A sign-sensitive challenge, `uniform_plus_sign_fails`, was added.
- **Lesson:** proof challenges can be too weak, and the audit strengthened them.

### E4. A coil claim was too strong (23 Nov): (b) + (d)
- **Where:** 4187d722 L1389 (24 Nov summary); commit `ad416f9`, "Audit the annular and embedding
  proofs, correct the coil claim".
- **Quote:** "a circular coil filament can lie entirely outside a given meridian half-space, and its
  field is a vacuum field throughout that half-space. This corrected an earlier coil claim."
- **What revealed it:** the audit, with a compiled counterexample. It is now a card on the talk's
  "errors caught by audits" slide.

### E5. The proposed interface sign test fails on the actual torus (Q-31): (d) + (e)
- **Where:** 4187d722 L1389 and L1436.
- **Quote:** "on Dommaschk torus A, Lean finds a point where the proposed sign test fails, and an
  outside calculation shows the same on torus C."
- **What was wrong:** the sufficient condition proposed in the 20 Nov source (S-21) does not hold on
  the project's certified tori. Certified evaluation refuted a route that had been planned
  (Q-31 had been "numerics first, untrusted").
- **Outcome:** that route to finite β was marked obstructed.

### E6. The contract had no embeddedness condition (AF-1): (b)/(f) leading to a definition fix
- **Where:** 4187d722 L371 and L576, 20 Nov.
- **Quote:** "Our contract has no embeddedness condition; S-9 sketches why the certified tori are
  embedded" (made audit item AF-1).
- **What revealed it:** a careful reading of an external source against the contract.
- **Outcome:** C1 gained an embeddedness requirement, proved for every certified example
  (`FieldTorus.embeddedTorus_of_irrational`, `dommaschk_Q16_embedded`, Q-36).

### E7. A note claimed more than the theorem proves (AW-F1, medium): (b)
- **Where:** subagent a778caa35e9f44c58, L1826.
- **Quote:** "'closedness without regularity' is an extension by junk values, and is described as
  removing a limit."
- **What was wrong:** the junk-value phenomenon of Lean's totalized definitions made a theorem look
  stronger than it is.
- **Outcome:** the wording in N-48 was corrected.

### E8. "A solution" versus "the solution" (AW-M7, medium): (b)
- **What was wrong:** the field-line certificates prove that a solution exists, while the notes say
  "the solution", which needs uniqueness.
- **Follow-up:** `ClosedIntervalODEAgreement.ode_eqOn_of_value` landed the same day (L2762), "a start
  on AW-M7". It is not yet applied to the certificate chains.

### E9. Totalization hazard in the bounce time (AW-K1) and the clipped action (AW-K2): (b) + (a)
- **AW-K1:** `oneWayBounceTime` evaluates to 0 when the integrand is not integrable, although the
  physical time is infinite. The reviewer found that every consumer already carries an integrability
  or finiteness hypothesis, so nothing is false. This is evidence that the hypothesis discipline held.
- **AW-K2:** the fixed-window clipped action is not the first-well action. A compiled counterexample,
  `launch_action_can_be_discontinuous`, shows the jump; the 24 Nov summary calls it "a compiled
  counterexample shows that merging wells can make the action jump". This is a proof challenge that
  documents a limitation.

### E10. Corrections from the 23 Nov audit (AV-M*), quoted in the plan excerpt at L1952: (b) and (d)
- **AV-M1 and AV-M2:** "'automatic for vacuum fields' was an overstatement"; the general form needed
  a convexity hypothesis (`imax_zero_of_convex`).
- **AV-M3:** gauge invariance was "now stated with hypotheses".
- **AV-M4:** the kinetic theorems need a global vector potential.
- **AV-M7:** "clause C2 for a field has only a vacuous instance (the toroidal field with ι = 0, which
  fails C1)".
- **AV-M8:** the Boozer chart does not pin the poloidal angle, so the ι of C2 is defined only modulo
  integers.

### E11. Errors found in a source assessment (4 Nov brief): (f) + (b)
- **Where:** 6bd52fb6 L282 and L451.
- **How checked:** 12 formulas re-derived in sympy (`scripts/kinetic_brief/check_brief.py`); 0 wrong
  claims in the brief.
- **What it exposed in the project's own model:**
  - AK-1: the kernel counts the full 3.5 MeV alpha energy as local heating, an assumption the G-2
    claims never state.
  - AK-2: the fixed-density burn models silently assume refuelling, so G-2's "(or forever)" variant
    is impossible.
  - N-32 called its 4-form anti-self-dual without an orientation; in the brief's orientation it is
    self-dual. Patch note N-37.

### E12. Untrusted numerics checking a source, including the checker's own bug (20 Nov): (f)
- **Where:** 4187d722 L443 and L462.
- **The checker's bug:** "the first far-wall run gave garbage because of the bug in my script"
  (Bessel derivative). After the fix, the source's numbers matched.
- **A scope finding the source did not make:** the stability window needs the wall within about 5%
  of the plasma radius (F = −0.003 at wall radius 1.10). The source states the close-wall assumption,
  so this is not an error. N-44 records it as a wall-stabilised benchmark.

### E13. Vacuities and overclaims from October, quoted in later transcripts: (b), (a), (e)
- **Vacuous C1 current clause:** codex 11-03 L70, "Audit repairs closed the vacuous C1 current
  clause". The LeanTheory slide card reads: "An early C1 allowed a degenerate surface, so every
  field passed. Fixed using Ampère's law; kept as a regression check."
- **Force balance:** `J × B = g` holds for every B and J when g is free (slide card).
- **Plasma law:** "allowed contradictory impurity and fuel values; now regression-checked".
- **MA-M1** (codex 11-01): the alpha-orbit existence horizon is "r₀/285000 s (1.49 μs at
  ψ₀ = psiStart, shrinking to 0 at the axis)"; the wording was corrected by AR-M5 and AR-M6.
- **Coil KAM certificate (e):** the residual bound is vacuous, "≈10⁹ against ≈10⁻³⁰ needed"
  (6bd52fb6 L106). The certified bound showed that the coil route is blocked.
- **Resolution correction (e/f), commit `e0278ce`:** "80x64 insufficient (weighted norm)". The
  earlier resolution was found insufficient after correcting the norm comparison.

### E14. The coordinator correcting its own claims and stale citations: (h)
- **17 Nov (94d5c602 L1010):** "Checking against the plan led to these corrections to what I told
  you before": `stable_band_of_sign_change` "is not in Lean yet", Q-6 was already done, and Q-3
  costs more than it had said.
- **4 Nov (6bd52fb6, notes alignment):** two stale names were fixed in `00-model-contracts.md`;
  "the nonexistent `currentFreeTransform_of_vacuum`" was replaced by per-torus C1 witnesses.
- **Trivial self-corrections about build state:** 6bd52fb6 L1150 and L1283 ("I was wrong earlier:
  the Landreman family-2 certificates were not all built").

### Other observations
- **Verdicts:** two assessed sources (the 4 Nov brief and the 20 Nov paper) had 0 incorrect claims
  among 22 and 30 checked. The value of those checks lay in exposing gaps in the project's own
  contract and models (E6, E11), not errors in the sources.
- **Arithmetic soundness:** the certificate auditor (a7709ff…) found "no checker in scope can accept
  false data". Negative radii make membership unsatisfiable, and `tail_add` is proved generally.

### Counts by class

The classes overlap, so each episode is counted under every class that applies.

| Class | Episodes | Count |
|---|---|---|
| (b) audit or inspection | E1–E4, E6–E11, E13 | 11 (dominant; 6 of them from the 25 Nov multi-agent audit) |
| (a) proof challenge or sanity theorem | E1 (fixture showed vacuity, only noticed in audit), E3 (sign-insensitive challenge strengthened), E9 (compiled counterexample), E13 (regressions kept) | 4, all supporting or post-hoc rather than the first trigger |
| (d) formalization revealed a falsity or missing hypothesis | E4, E5, E10 (hypotheses added), E13 (C1 needed Ampère's law) | 4 |
| (e) certified versus untrusted numerics | E5, E13 (coil residual vacuous; 80×64 resolution insufficient) | 3 |
| (f) independent non-Lean check | E6, E11, E12 (sympy, float numerics) | 3 |
| (h) coordinator checking an agent's report | E1, E2, E14, plus the notes reviewer's name-link check | 4 |
| (g) user | none found an error; the user triggered the key audit ("then do a full audit") and the BandSpec fix, and set the C2 decision | 0 |
| (c) swiss-watch | no direct transcript episode; indirect evidence below | 0 |

Indirect evidence for (c):
- AW-K1 shows that hypotheses carried downstream prevented the junk value from producing a false
  theorem.
- The BandSpec regression shows that a stronger contract rejects the old non-physical fixture.

### Routine debugging compared with substantive catches
- **Lean compile errors in the transcripts:** 3, all in one 2-minute episode (the BandSpec draft,
  25 Nov 03:04): unknown namespace, `NullSingletonClass` instance, unknown `coordVec_apply`.
  All routine.
- **Linter and header issues:**
  - unused-tactic warnings while drafting BandSpec;
  - missing `Authors:` lines (24 and 25 Nov);
  - 267 linter warnings in 9 on-demand modules.
- **Other routine bugs:** a cast mistake in a server test example (17 Nov), and the Bessel-derivative
  bug in a Python checker (20 Nov).
- **Infrastructure and maintenance:** stale-module rebuilds, rsync and partial build copies,
  toolchain merge, cache fetch, disk cleanup. This makes up most of the transcript volume.

Substantive catches number about 14 episodes, but nearly all come from audits (especially the
25 Nov six-reviewer audit) and source assessments rather than from Lean failing.

### Judgment
- **Where the evidence is strong:** these transcripts show strongly that strict audits (with
  adversarial subagents, coordinator re-checks in code, and witness constructions) caught real
  modeling errors. The clearest are:
  - a vacuous contract clause (E1);
  - headline claims resting on out-of-repository evidence (E2);
  - a wrong sign (E3);
  - an overstrong coil claim (E4);
  - overclaims built on junk values (E7) and on existence-only results (E8).
  Each led to Lean changes with regression theorems.
- **Proof challenges:**
  - They mattered mainly as the form that fixes take: regressions such as `dirac_not_admissible`,
    `uniform_plus_sign_fails`, and the Ampère-based C1 regression.
  - Their witnesses are what make a finding concrete.
  - Twice the existing challenges were too weak or were misread: a sign-insensitive check (E3), and
    a vacuity witness written as a positive fixture (E1).
- **The small kernel:** it was unchanged throughout and scanned cheaply, which let audits focus on
  the contract and theory layers, where all the errors were.
- **Lean revealing falsity directly:** shown by Q-31 (a certified point where the sign test fails)
  and the compiled coil counterexample, though only through summaries.
- **Swiss-watch:** these transcripts cannot support claims about it. No development session is
  present, and no case was seen where a downstream compile failure exposed an upstream error. The
  git history and the note "failed attempt" sections are the place to look for that.

# Appendix D. Swiss-watch evidence under the intent criterion: git history, plan, audits

Read-only survey of `git log` (10 Oct – 30 Nov 2026), commit bodies, `notes/implementation-plan.md`
(§9 progress log, §10, §13 implementation log, RG.4), `progress/*.md`, `notes/audit/*.md`,
`workstation/REVIEWED.md` and the theory notes cited below.

**Criterion used (per the user's clarification).** The dividing line is *intent*. A case is
**swiss-watch** if the error surfaced while an agent was trying to *advance* the theory or design
(prove the next theorem, state the next definition, instantiate on a real candidate, build a
certificate, plan the next step), and the failure pointed at an *upstream* object (definition, law,
interface, contract clause, claim, plan, generated data, tool). It is **audit** if the work's goal
was to catch errors (review, red-team, witnesses written to test a definition), even if a Lean proof
was used. Mixed cases are marked.

Kinds: **[build]** compile/kernel failure; **[unprovable]** expected statement not provable/false;
**[unstatable]** downstream object cannot be properly stated / hypothesis cannot be discharged;
**[impossible]** planned instance/composition/design step impossible or degenerate;
**[refused]** certificate/kernel check refused generated data; **[contradicted]** a later result
contradicts an earlier claim or design assumption.

Assessment classes referred to (from `2026-11-30-verification-mechanisms-assessment.md`):
App. A (a)–(g), App. B (a)–(h); (b) audit, (c) swiss-watch, (d) formalization refuted an informal
claim, (e) certified numerics vs untrusted numerics, (f) outside check.

---

### Part 1. Known cases re-examined

### 1. Kernel transport law: `D ≥ Dmin > 0` and the Neumann axis condition — **swiss-watch [impossible], confirmed**

1. **Commits:** law introduced `9d1460c7` (20 Oct 10:32, Phase 1); failure recorded `a390962b`
   (20 Oct 11:26, Phase 2); fixed `e647fdb0` (20 Oct 12:19, Phase 3).
2. **Upstream object** (`git show 9d1460c7:PlasmaLean/Kernel/Transport.lean`):
   ```lean
   class TransportLaws (c : RadialCoefficients) : Prop where
     ...
     Dmin_pos : 0 < c.Dmin
     /-- `D ≥ Dmin` on `[0,1]`. -/
     D_lower : ∀ ψ ∈ Icc (0 : ℝ) 1, c.Dmin ≤ c.D ψ
   ...
     /-- No-flux (regularity) condition at the magnetic axis. -/
     axis : ∀ t ∈ Icc 0 τ, u.Tψ 0 t = 0
   ```
3. **Intent / downstream failure:** building the M2 core-temperature barrier on a real flux
   coordinate (progress). `progress/2026-10-20-progress-3.md` l.57:
   > **Kernel limitation found.** `TransportLaws` demands D ≥ D_min > 0, which no coordinate with
   > ψ ∝ r² can satisfy at the axis. M2 therefore uses a separate degenerate-axis class.

   Plan §9 Phase 2: "The kernel's D ≥ D_min > 0 is incompatible with ψ ∝ r² coordinates. Phase 3
   relaxes the kernel." The M2 theorem was proved through a side class (`DegenerateAxis`,
   `AxisFreeSolution`), i.e. the kernel instance was impossible.
4. **Fix:** `e647fdb0` kernel docstring "## Kernel change (2026-10-20)": "`D ≥ 0` replaces
   `D ≥ Dmin > 0` … In the normalized toroidal flux `ψ ∝ r²` near the axis, `⟨|∇ψ|²⟩ ∝ ψ`, so
   `D = χ⟨|∇ψ|²⟩` vanishes at the axis"; `AxisKind` regular/degenerate, no axis condition at a
   degenerate (Fichera outflow) axis.
5. **Earlier classification:** (c) swiss-watch (A1). Keep: fully swiss-watch.
6. **Lifetime/impact:** under 2 hours; M2 used a workaround class meanwhile; no theorem invalid.

### 2. PoloidalAngle about a fixed reference point (AR-L4) — **mixed: audit-rated low, escalated by a design step; swiss-watch [impossible] decisive**

1. **Commits:** definition `03e49c09` (30 Oct); audit row AR-L4 `fc82e6b4` (31 Oct 14:01);
   escalation `f17dd186` (31 Oct 17:22, N-33 design study); fix `151d0f83` (31 Oct).
2. **Upstream** (`git show 03e49c09:PlasmaLean/Theory/Contract/StellaratorContract.lean`, l.264–279):
   ```lean
   structure PoloidalAngle (R z : ℝ → ℝ → ℝ) (R₀ z₀ : ℝ) (Θ : ℝ → ℝ → ℝ) : Prop where
     continuous : Continuous (fun p : ℝ × ℝ => Θ p.1 p.2)
     polar : ∀ θ φ, ∃ r, 0 < r ∧ R θ φ - R₀ = r * cos (Θ θ φ) ∧ z θ φ - z₀ = r * sin (Θ θ φ)
     wind_θ : ∀ θ φ, Θ (θ + 2 * π) φ = Θ θ φ + 2 * π
     wind_φ : ∀ θ φ, Θ θ (φ + 2 * π) = Θ θ φ

   @[expose] def IotaOnTorus (B : Space → Space) (R z : ℝ → ℝ → ℝ) (ι : ℝ) : Prop :=
     FieldTorus B R z ι ∧ ∃ R₀ z₀ : ℝ, ∃ Θ : ℝ → ℝ → ℝ, PoloidalAngle R z R₀ z₀ Θ
   ```
3. **Audit view (low):** AR-L4 "It is not proved that ι is independent of the parametrization or of
   the reference circle. A fixed reference circle excludes strongly shaped tori".
   **Progress view:** the N-33 design study of the Dommaschk KAM certificate (intent: plan C1 for
   the real candidate), `notes/theory/dommaschk-kam-certificate.md` (O3):
   > **(O3) The contract cannot hold for any torus of this field: the poloidal angle needs a fixed circle.**
   > - **Torus A fails it.** A grid search over fixed points `(R₀, z₀)` finds at most **73 of 256**
   >   cross-sections enclosing a common point …
   > - **Consequence.** `candidate_currentFreeTransform` is correct but its torus hypothesis is
   >   unreachable for this candidate.

   Plan: "**Blocker found (contract):** … `candidate_currentFreeTransform`'s torus hypothesis cannot be
   met as defined. Audit item AR-L4 is raised to a blocker".
4. **Fix:** `151d0f83` "poloidal angle about a continuous periodic reference curve (unblocks C1 for
   non-planar axes)"; fixtures `wander_poloidalAngle`, `wander_not_poloidalAngle_const`.
5. **Earlier:** (b) raised, (c) escalated. Agree; under the intent rule the decisive detection
   (what made it a blocker and got it fixed) is swiss-watch.
6. **Lifetime:** 1 day. Would have blocked every C1 claim for the actual candidate.

### 3. AC-1: C2 not tied to the physical field — **mixed: audit-low (AR-L5), decisive swiss-watch [unstatable] while planning C2 for the candidate**

1. **Commits:** C2 `03e49c09` (30 Oct); AR-L5 `fc82e6b4` (31 Oct); found `c159a5ef` (1 Nov 14:08,
   N-34 design); fixed `5fb47ac1` (1 Nov 17:07).
2. **Upstream** (`03e49c09`, StellaratorContract l.591–597, 642–644):
   ```lean
   structure OmnigeneityContract (F : BoozerField) (c κmax : ℝ) : Prop where
     region_pos : 0 < c
     kappa_nonneg : 0 ≤ κmax
     drift : ApproxOmnigenousOn F c κmax

   theorem constField_omnigeneityContract {B₀ ι₀ G c : ℝ} (hG : G ≠ 0) (hc : 0 < c) :
       OmnigeneityContract (constField B₀ ι₀ G) c 0 :=
   ```
3. **Intent / failure:** N-34 §5 "Beyond one torus: the path to C2" (designing C2 for the Dommaschk
   candidate). `notes/theory/dommaschk-qs-defect.md` §5.1:
   > `Contract.OmnigeneityContract F c κ` is a statement about an arbitrary `F : BoozerField`. Nothing
   > ties `F` to the physical field. … The open audit item "C1/C2 common witness" (AR-L) is the same gap.

   The statement "the candidate satisfies C2" could not be stated meaningfully with the upstream
   clause. Audit AR-L5 (low): "C1 (Cartesian `B`) and C2 (`BoozerField`) concern different objects, so
   there is no common witness".
4. **Fix:** `5fb47ac1`: `OmnigeneityContract B Ω c κ := ∃ F, BoozerModelOf B Ω c F ∧ BoozerModelOmnigeneity F c κ`.
5. **Earlier:** A: (c) "by composition planning, partly (b)"; App. B item 25: (b). Reclassify App. B to
   mixed, primarily swiss-watch.
6. **Lifetime:** 2 days; no C2 claim depended on it.

### 4. `no_flowFieldG`: the KAM interface could not represent the target — **swiss-watch [impossible], Lean-proved**

1. **Commit:** `b1faabc7` (31 Oct), "FlowFieldG gains a dphi-component of the flux primitive (needed: no_flowFieldG)".
2. **Upstream:** the `FlowFieldG` flux-primitive identities without a dφ-component (pre-diff):
   ```lean
   flux_b : ∀ u z : FA, IsUnit (RofG R₀ u) →
     phiD (xB u z) Pap * Ring.inverse (RofG R₀ u) ^ ka =
       PolyExpr.eval (xB u z) nZp * Ring.inverse (RofG R₀ u) ^ p
   ```
   and the N-33 claim (§2.4, quoted in the note): "The flux primitive of the target exists as a
   Laurent polynomial without `dφ`-component".
3. **Downstream:** instantiating the target as a `FlowFieldG` (N-33 item 5). Theorem:
   ```lean
   theorem no_flowFieldG (F : FlowFieldG) (hR : F.R₀ = dkR0) (hn : F.nZp = nZp)
       (hc : F.Pcp = PolyExpr.const 0) : False
   ```
   Plan: "The target needs a dφ-component in the KAM flux primitive (⟨B_z⟩ = c₀ ≠ 0; proved:
   `DommaschkKam.no_flowFieldG`)".
4. **Fix:** field `Pcp`, identities `∂_φ a − ∂_R P_c = w X_z`; rational field `Pcp := const 0`, "all G modules unchanged otherwise".
5. **Earlier:** A10 (c); App. B 10 (d [c]). Swiss-watch, fully.
6. **Lifetime:** hours (interface `b76724ae`, same day).

### 5. Mu3 generator bug — **swiss-watch [refused], confirmed**

1. **Commits:** `687915c1`, `b0ecc279` (records), fix `9f20af15` (25 Oct).
2. **Upstream:** generated `Mu3Adm` data from `lam_emit_kam.py` (sequential literal substitution).
3. **Downstream:** workstation build of the λ ∈ [1/8, 3/16] cell. `workstation/REVIEWED.md`:
   > failed: Lean, `Mu3Adm` line 144 `BHM 5 + EHM 5 ≤ 1623/10000` (decide +kernel did not reduce to true)
   > … Lean `BHM 5 + EHM 5 = 1629/10⁴` (emitted ball data, index 5 = Z) but the majorant script used
   > az0 = 1623/10⁴, so the emitted bound is false
4. **Fix:** `9f20af15` "fix double substitution in the Adm/Exact emitter, exact validation of emitted bounds".
5. **Earlier:** (c)/(e). Fully swiss-watch.
6. **Lifetime:** hours; no damage.

### 6. Uniform majorant "node invalid" — **swiss-watch [impossible] (upstream estimate design)**

1. **Commit:** `adef04e9` (25 Oct, record); fix per-node majorants (Phase 11, 25 Oct).
2. **Upstream:** `lam_maj.py` bounding the three inverse-square-root nodes by one uniform g.
3. **Downstream:** the next pitch cell. Plan: "needs g²(1 − λ₁·mQQ·g²) ≥ 1, impossible for
   λ₁ > 1/(4·mQQ) ≈ 0.157. An artifact of the bound, not of the field."
4. **Fix:** `Theory/KAM/PolyExprSMajQG.lean` per-node majorants.
5. **Earlier:** App. B 14 (c). Keep. (The later Mu4 smallness failure 2.64, `c9b0edc2`, is an honest
   quantitative negative, not an upstream error.)

### 7. γ₂ = 0.3646 from the oracle — **reclassify (e) → swiss-watch [unprovable], with caveat**

1. **Commit:** `0408276f` (31 Oct, N-33 items 2 and 4).
2. **Upstream:** oracle constant in N-33 (§3.3 and plan table row 4): "`Diophantine (ι_A/2) 0.1193 1`
   and the `|k| ≥ 2` constant 0.3646".
3. **Downstream:** proving the Diophantine split for torus A as a certificate input (progress). The
   statement with 0.3646 is false; refuted by
   ```lean
   theorem dkOmegaA_not_split_high (d : ℝ) : ¬ DiophantineSplit dkOmegaA d (3646 / 10000) 1 1
   ```
   N-33: "**Correction.** The oracle's high-mode constant 0.3646 is invalid; the true value is 0.364559 at k = 8."
4. **Fix:** γ₂ = 0.3645 (`dkOmegaA_split`).
5. **Earlier:** (e). The planned statement was unprovable during certificate construction, so it
   is swiss-watch by intent. Caveat: no log records a failed proof attempt; the rejected fixture was
   written deliberately ("both constants are within 10⁻⁴ of optimal").
6. **Lifetime:** same day; caught before use.

### 8. "80 × 64 suffices" — **swiss-watch [contradicted], mechanism partly numerics**

1. **Commits:** claim in plan entry "KAM oracle at 80 × 64" (1 Nov); correction `e0278ce1` (1 Nov).
2. **Upstream:** plan: "Torus C meets the N-33 requirement (e₀ ≲ 2 × 10⁻²³) by about 13× at 80 × 64".
3. **Downstream:** assembling the exact constants chain (items 6–7). `notes/theory/kamflow-g-status.md`:
   > The "13× at 80 × 64" compared the *sup* flow error with the required `e₀`. The KAM step needs the
   > *weighted* norm `‖E‖_r` … **So 80 × 64 does not suffice with the current Lean constants**
4. **Fix:** certification resolution 96 × 80.
5. **Earlier:** C2 (e); App. B 16 (c [e]). Swiss-watch by intent; the estimator is an untrusted
   mirror of the Lean constants, so the mechanism is partly numerics.
6. **Impact:** small: the 96 × 80 run had already been queued "for margin".

### 9. MA-M1: supplied near-QA orbits; band-method limits — **mixed: audit raised; progress work found the hypothesis cannot be discharged [unstatable]**

1. **Commits:** audit `f6b500b8` (30 Oct 10:13); existence work `dd543df0`, plan `7358b495` (30 Oct 13:07).
2. **Upstream:** `BoozerGCOrbitOn … T` with `pos : ∀ t ∈ [0, T], 0 < ψ t` in the hypotheses of
   `alpha_trapped_reactorQA_averaged` (model audit MA-M1 "Supplied Boozer orbits: no existence, and
   axis-crossing orbits are excluded by hypothesis").
3. **Downstream:** proving existence to discharge the hypothesis. Lean:
   ```lean
   theorem Dpsi_gt_psiStart {T : ℝ} (hT : 0 ≤ T) : psiStart < Dpsi T
   theorem band_empty_Tav : psiEdge < 2 * Dpsi Tav
   ```
   Plan: "Passing alphas born that close to the axis can reach it, so the ψ > 0 chart is the
   obstruction; route (iii), coordinates through the axis, would change the model statement (user decision)."
4. **Fix:** claims restated (band of births, explicit ≈ r₀/285000 horizon); AR-M5/M6 relabelled the
   theorems as limits of the method. Open.
5. **Earlier:** (b) then (d). Reclassify: audit detected the gap; the swiss-watch part is that the
   discharge attempt showed the hypothesis cannot be met with the ψ > 0 Boozer chart model.
6. **Lifetime:** 10 days (20 → 30 Oct) for the claim; partly open.

### 10. MA-M2 (alpha at rest) — **audit; not swiss-watch**
Found by the model audit `f6b500b8`; the discharge (`reactor_alpha_confined_nonvacuous_35MeV`) succeeded,
so no downstream failure. Keep (b).

### 11. AR-H1: vacuous C1 current clause; "family 2 fails C1" — **audit; not swiss-watch**
Found by the refresh audit `fc82e6b4` by reading `SurfaceData.Spans` (audit text: "Because the section is
part of the existentially chosen `S`, the clause is vacuous"), confirmed by `netToroidalCurrent_pinch`.
No progress step failed: the "family 2 fails C1" theorem was a should-fail fixture that passed for the
wrong reason. **AR-M1** (`ι ≥ ι_min > 0` excludes the left-handed Dommaschk target, ι ≈ −0.22) is an
audit catch that *pre-empted* a swiss-watch failure: the Dommaschk C1 current clause landed in the same
fix commit `1aaab9e1`. No earlier progress record of the handedness problem (`git log -S 'left-handed'`
first hit is `fc82e6b4`).

### 12. AV-M7 (C2 has only a vacuous instance) — **reclassify: the swiss-watch signal [impossible] appeared on 1 Nov; the audit labelled it on 23 Nov**

1. **Commits:** `4a745084` (1 Nov 16:44, N-34 complete), `5fb47ac1` (1 Nov 17:07, AC-1 fix),
   audit `0a58eeaa` (23 Nov 12:14), contract assessment `0cf758f5` (23 Nov 17:59).
2. **Upstream:** the chart form of C2 after AC-1 (`BoozerModelOf` = exact Boozer chart on a region).
3. **Downstream signals during progress work:**
   - N-34 §5.2 (`c159a5ef`): "Between tori there are island chains, so `BoozerModelOf` is
     **unsatisfiable** for this field on any open region that contains a resonant surface. …
     So an exact chart exists only for integrable fields."
   - Plan, N-34 complete: "Open: … C2 (AC-1, a Boozer model tied to the field; a volume Boozer chart
     does not exist exactly for this non-integrable field)."
   - Plan, AC-1 fix (`5fb47ac1`): "Field-level C2 instance so far: ∇φ (vacuous, ι = 0)."
   - `BoozerModel.lean` docstring: "**Not covered.** Existence of a Boozer chart for a non-integrable
     field (none exists on a region containing islands, N-34 §5.2, so no Dommaschk C2 claim is made)".
   - 23 Nov contract assessment (`0cf758f5`): "C2 has no field instance and its Boozer-chart form
     cannot at present be instantiated by a certified field".
4. **Fix:** user decision 23 Nov "both forms of C2 are allowed (chart form and band form)" → band
   form (`fe4c12f0`, then `81b8227f`, `3b378a02`).
5. **Earlier:** A6 (b), App. B 25 (b). Reclassify as **mixed**: the impossibility of a non-vacuous
   instance on the real candidate was found by progress work on 1 Nov (swiss-watch) but recorded as
   "open work", not as a clause defect; the audit of 23 Nov named the vacuity. The watch jammed; nobody
   read the jam as an upstream error for three weeks.
6. **Lifetime:** 1 Nov → 23 Nov (band form allowed); still open.

### 13. AW-H3: band form of C2 satisfiable by a point mass — **audit, with a missed swiss-watch signal; later a genuine swiss-watch catch on the real candidate (see 23)**

1. **Commits:** definition `fe4c12f0` (23 Nov); fixture `ad416f9a` (23 Nov); N-125 note `1514c0e6`
   (25 Nov 02:41); audit `a8be27e5` (25 Nov 08:17); fix `81b8227f`.
2. **Upstream:** `GuidingCentreBand` with free birth measure, support, fraction, `0 < horizon`, excursion.
3. **Signal during progress:** N-125 (`common-local-littlejohn-time.md` l.11), written while proving a
   band instance for the candidate:
   > This local ODE argument works at every regular vacuum seed. It gives no computable lower bound on
   > $T$ or $f$.

   The genericity of the instance (i.e. vacuity) was visible, but it was reported as C2 progress.
4. **Detection:** audit AW-H3 ("instances of the band clause carry no design content unless the
   horizon, the population and a fraction floor are fixed inputs").
5. **Earlier:** A7 (b). Keep audit as primary; note the progress-time signal that was not escalated.
6. **Lifetime:** 2 days.

### 14. AF-1: embeddedness missing from C1 — **not swiss-watch (source assessment / audit)**

1. **Commits:** raised `5c89c5ac` (20 Nov, N-42 source assessment); clause `a5f9ffa7` (23 Nov, user
   decision); proofs N-52 (23 Nov).
2. **Detection:** plan RG.4: "**AF-1 (low, open):** the contract predicates `FieldTorus` and
   `NestedTori` (with `PoloidalAngle`) do not assert that the invariant torus is embedded … The source of
   N-42 (S-9) sketches why the certified Dommaschk tori are embedded". This is an outside-source reading.
3. **Weak corroboration in progress work:** N-48 (`form-kernel-tauceti-complex-geometry.md` l.696):
   "Not done: the statement on TauCeti's torus and its de Rham cohomology; embeddedness (the map need not
   be injective or an immersion)" (an unstatable-on-the-manifold signal, after AF-1 was raised).
4. **Reverse effect worth noting:** plan: "`CurrentFreeTransform` is not changed: no existing C1 instance
   proves embeddedness, and changing the structure would have broken all of them."
5. **Earlier:** App. C E6 (b)/(f). Keep; not swiss-watch.

### 15. Launch-connected first wells (N-54 → N-59) — **reclassify (f → a) to swiss-watch [impossible], detected by float refinement**

1. **Commits:** screen `79754d35` (23 Nov 19:30); definitions and counterexample `66d7da7d` (23 Nov 21:07).
2. **Upstream:** the screen's notion of the fixed-action bounce class (action of the well containing
   the launch, assumed continuous in launch phase); informal, not a Lean definition.
3. **Downstream:** following a prescribed action around the full circle (progress). N-54 table:
   > At 128 launch phases the action residual was below 1.4 × 10⁻⁹. Near α = 2.8108 and 0.36725 a local
   > maximum crosses the mirror height. On refining the launch, the turning point jumps by about 0.09 rad
   > and the prescribed action lies in the gap between two bounce classes. Retire this full-circle branch.
4. **Fix:** `LaunchWell` first hits, strict caps; Lean shows the old notion can jump:
   ```lean
   theorem launch_action_can_be_discontinuous :
       ∃ f J : ℝ → ℝ, Continuous f ∧
         (∀ h ∈ Icc (1 : ℝ) 2, ∃ l r, LaunchWell f (-1) h l r ∧ J h = action f 1 l r h) ∧
         ¬ ContinuousWithinAt J (Icc 1 2) 1
   ```
5. **Earlier:** App. B 19 (f → a). By intent: swiss-watch (impossible design step), mechanism untrusted numerics.
6. **Lifetime:** hours; a branch retired, definitions changed for all later work.

### 16. Q-31 / N-55: the source's pressure-interface test cannot hold on torus A — **reclassify (d/e) to swiss-watch [impossible instance]**

1. **Commit:** `cf1d275a` (23 Nov).
2. **Upstream:** the sufficient condition of the N-42 source (method N-44), rated correct by assessment N-42.
3. **Downstream:** applying it to the actual torus A (C3 route). Lean:
   ```lean
   theorem exactTorusA_field_normalDerivative_obstruction {u z : FA} (h : ExactTorusA u z) :
       ∃ φ ∈ Set.Icc 0 (1 / 5), ∀ w : ℝ × ℝ,
         let B := DommaschkQA2R.field DommaschkQA2R.candidate (surface u z 0 φ)
         0 < ⟪B, tangent φ (cylindricalJet u z φ) w⟫ →
         0 < ⟪B, deriv (fun t => unitNormal u z (t*w.1) (φ+t*w.2)) 0⟫
   ```
4. **Outcome:** route closed for A (RG.3: "source sign test fails on A").
5. **Earlier:** App. B 11 (d/e). Swiss-watch by intent: a correct upstream method that is inapplicable
   to the real candidate (an upstream *plan* error, not a false theorem).

### 17. Narrow radial action bracket (N-190/N-195) — **reclassify (e [c]) to swiss-watch [impossible design step]**
`bd83e430`, `47c645b4` (25 Nov), closeout 26 Nov. Plan: "seven directed-arithmetic cells on the opposite
section put the true first-well action above the target by more than 3/2000 throughout radii 0.470–0.478".
The upstream object is the plan's fixed full-period chart on the narrow strip; it moved to the wide strip
or phase-dependent faces (N-212). As the assessment notes, N-60's local data foreshadowed it and no note
had claimed it.

### 18. Helical equilibrium under the Phase 3 core barrier — **reclassify (d) to swiss-watch [contradicted]**
`29ccd0fe` (20 Oct, Phase 4). `progress/2026-10-20-progress-5.md`: "**The helical equilibrium is
Mercier-unstable.** … so the Phase 3 helical core barrier sits on an unstable equilibrium." Found while
building the general Mercier index (progress), contradicting the Phase 3 design assumption (`e647fdb0`).
Fix: Solov'ev family becomes the primary G1+G2 rung. Same pattern, Phase 9 part 4: "Landreman family 1 is
Mercier-unstable on every surface (proved)" → "a stable finite-β stellarator rung must come from …".

### 19. Landreman family 1 extraction — **reclassify (d) to swiss-watch [contradicted] by intent**
`be623752` (21 Oct, Phase 8). N-5: "**Correction (2026-10-20, from the F1 formalization …):** the paper's
family 1 is §2, eqs. (2.1)–(2.29), not "Eqs. 10–30". The family-1 magnetic axis (2.19) is **not planar**"
(`axis_nonplanar`). The formalization was progress work (the first finite-β equilibrium), and it
contradicted the upstream note's extraction (axis, plasma region Ω_δ).

### 20. Available-energy integrand; relative-entropy identity — **partly**
- **B4** (available-energy kernel "vanishes for opposite signs"): refuted by
  `availableEnergyKernel_pos_of_opposite_signs`, which "came out of the exact zero-set characterization"
  (App. B 7) during Phase 1 T8 work → swiss-watch by intent [contradicted].
- **B3** (relative entropy): flagged "unchecked" in plan §1 by inspection and refuted by sympy before the
  Lean counterexample `old_identity_false` (`7d90add9`). Not swiss-watch (inspection/outside check).

### 21. κ values 2× optimistic — **partly swiss-watch [contradicted]**
`c159a5ef` (1 Nov). Plan: "Correction: the N-31 κ figures are about 2× optimistic (mode truncation)", found
while designing the certified QA defect (progress) with the true sup of ∂_{φ_B}|B| (0.0090 vs 0.0051).
Mechanism: computation vs oracle (e/f). By intent: swiss-watch; notes only.

---

### Part 2. New cases not in the assessment

### 22. Kernel K2: temperature-independent diffusivity cannot carry "one consistent plasma" — **swiss-watch [unprovable/impossible design]**

1. **Commits:** finding `29ccd0fe` (20 Oct, Phase 4); kernel change `86772fa9` (20 Oct, Phase 5).
2. **Upstream** (kernel after the first change): `D dD : ℝ → ℝ` (temperature-independent; docstring of
   `86772fa9`: "Previous version …: `D dD : ℝ → ℝ` (temperature-independent, semilinear operator …)").
3. **Downstream:** designing the coupled transport–MHD result. `progress/2026-10-20-progress-5.md` l.23:
   "the finding that pressure consistency requires an *upper* temperature barrier, which needs a
   temperature-dependent diffusivity (kernel extension K2)". Kernel docstring of `86772fa9`:
   > With a temperature-independent `χ` every ignited configuration runs away, and a two-sided band (lower
   > *and* upper barrier) with fixed `χ` forces `Q ≤ ≈ 6` (0-D obstruction, note §3.2 Finding 2)
4. **Fix:** `D : ℝ → ℝ → ℝ`, `dDT`, `DT_deriv` (K2). The same docstring records a downstream constraint on
   the fix: "no joint regularity law is imposed (it would exclude the existing flux-geometry instances…)".
5. **Earlier:** not listed (the assessment says "only two kernel corrections"). This is a third kernel
   change forced by a downstream design step; the kernel was too narrow rather than wrong.
6. **Lifetime:** same day.

### 23. M1 target with constant τ_E is unprovable at the top of the window — **swiss-watch [unprovable], plan-spec error**

1. **Commit:** `9d1460c7` (20 Oct, Phase 1).
2. **Upstream:** plan §5 M1: "**Invariant temperature window** [T_lo, T_hi] ⊂ [10, 30] keV for all t ≥ 0,
   given τ_E ≥ τ* and an auxiliary-power range."
3. **Downstream:** proving `m1_burn_window`. Lean shows the upper side fails:
   ```lean
   theorem m1_constant_tau_runaway [BoschHaleDT sv] [PowerBalance m1Plasma sv Paux τE T]
       {t : ℝ} (hP : 0 ≤ Paux t) (hτ : 2.5 ≤ τE t) (hT : T t = 30) :
       0 < m1Plasma.netHeating sv (Paux t) (τE t) (T t)
   ```
   Plan Phase 1 "Findings that change the plan": "With constant τ_E the 0-D model runs away above 30 keV,
   so the upper barriers need a confinement-degradation law."
4. **Fix:** upper side under a supplied degradation hypothesis; later IPB98-derived (Phase 2).
5. **Earlier:** not listed. Minor; the target, not a definition, was wrong.

### 24. Chart-form C2 unsatisfiable for any non-integrable candidate (N-34 §5.2) — **swiss-watch [impossible]**
Recorded under case 12; it deserves its own line because it is the upstream cause of AV-M7 and of the
band form. `c159a5ef`/`5fb47ac1` (1 Nov): "`BoozerModelOf` is **unsatisfiable** for this field on any open
region that contains a resonant surface". Resolution path: 23 Nov user decision (band form allowed).

### 25. `eval_cert` builder emits an ill-typed term — **swiss-watch [build/refused], tooling**
`2d620d2e` (26 Oct, Phase 16 stages 8–9). Plan: "the builder emits an ill-typed `Fin.ofNat._proof_1`
application (kernel type mismatch on `NeZero (5+1)`). This is a bug in `PlasmaLeanMeta/EvalCert`".
Found while converting certificates (progress). Fix: "*Dependent arguments* (`depPositions`,
`filterDep`) … This was the ill-typed `Fin.ofNat._proof_1` term of stage 8", with regression
`evalCert_finOfNat_fixture`. The same fix unblocked `RationalStellaratorCoilsGrad` ("stuck at `Pz`",
"`zipL add1`"). Upstream object: an untrusted metaprogram; the kernel refused its output.

### 26. Sector certificate cannot carry a thermal C2 band (N-214) — **swiss-watch [impossible composition], contradicting N-210's framing; mixed with AW-H1/H3**
1. **Commit:** `f7ba74b8` (26 Nov), "Work on RG.5 item 2 (C2 on the actual field)".
2. **Upstream:** N-210 (`2b25061c`, 25 Nov 07:42): "The new C2 evidence gives a connected family of genuine
   magnetic wells on these same tori's interpolated birth chart."
3. **Downstream:** `label-drift-and-sector-scales.md` l.72:
   > So a `BandContract` proved through the present sector would have a horizon near 10⁻⁹ s for thermal
   > particles, which is no better than the ballistic bound. **The local sector certificate cannot be the
   > basis of a thermal C2 band.**
4. **Fix:** campaign redesigned (N-216 wide tube).
5. **Note:** the AW audit (25 Nov) had already relabelled the sector results "field-line statements
   only"; N-214 is the quantitative progress-side confirmation. The sector campaign notes were affected in
   framing ("C2 evidence"), not in theorems.

### 27. Label gradients do not follow from the existing slab certificates (N-215) — **swiss-watch [unstatable: hypothesis cannot be discharged]**
1. **Commits:** claim `f7ba74b8` (N-214, 26 Nov 18:01); correction `59f0555a` (N-215, 26 Nov 18:12).
2. **Upstream:** the certificate interface `FieldBounds.quadratic` (one-sided) and the N-214 claim
   "A certified enclosure of the label gradients on the signed traces (routine with the existing Jacobian
   certificates)."
3. **Downstream:** `lipschitz-labels-and-backward-bounds.md` l.25:
   > Each slab certificate (`FieldBounds.quadratic`) is an **upper** bound `⟪w, J̃ w⟫ ≤ μ ‖w‖²` … A label is
   > the map back to the section, so its Lipschitz constant needs the opposite inequality,
   > `⟪w, J̃ w⟫ ≥ −μ′ ‖w‖²`, which no Step record contains and no generated module proves.
4. **Fix:** `Fields.BackwardDistance` (`norm_sub_le_exp_mul_of_lower`) and lower Jacobian bounds
   (`Design.DommaschkJacobianLower`, N-216 stages 2a–3).
5. **Lifetime:** 11 minutes for the claim; the interface gap existed for the whole campaign.

### 28. `BandContract` on the real candidate: fraction 1 by construction; the real result not expressible — **swiss-watch [degenerate instance / unstatable], after the period**
1. **Commits:** `3153d3b8`, `34b7d503` (28 Nov, N-216 stage 5); decision `3b378a02` (28 Nov).
2. **Upstream:** `BandContract` / `BandSpec.Admissible` of N-213 (`81b8227f`), the fix for AW-H3.
3. **Downstream:** instantiating it for QA2R (`DommaschkWideTubeRows000Band.band_contract`).
   `wide-tube-label-campaign.md` caveats:
   > 1. **The support is defined through the reference population.** It is the interior of the set of
   > trapped births that are good, so every support point is in the reference and the fraction 1 holds by
   > construction. … this is the weakness named in audit finding AW-H3, addressed only in part.
   > 2. … The sharper content is the label statement of stage 4, which is not expressible in the band form.
4. **Fix:** acceptance rule applied at review (`3b378a02`): "An instance counts as C2 progress only if its
   horizon is stated against the bounce time, its excursion against the orbit width, and its support is
   given independently of the trapped reference population". Lean definition unchanged.
5. **Significance:** the N-213 fix of an audit finding was itself shown insufficient by the first real
   instance, the clearest case of a contract weakness jamming on contact with the candidate.

---

### Part 3. Not counted (honest negatives, limits, tool limits)
- Coil-KAM residual ≈ 10⁹ vs 10⁻³⁰ (`40170ba0`, `3d6f65d3`), Mu4 smallness 2.64 (`c9b0edc2`), "re-anchored
  trapped-alpha bound cannot close with absolute amplitudes" (Phase 11): quantitative negatives about
  the target, not upstream errors.
- "the kernel refuses `Nat.pow` above 2²⁵ bits (emitters use shifts)" (N-33): tool limit.
- `not_C1_iotaMin_A` (`205facf0`): ι_A < 6/25 was known; threshold chosen per pair.
- Generic `FlowField` interface (`4c662aeb`): planned generalisation, no failure recorded.
- Q-25/N-30, rational field fails C2 (`fde7a645`, `6377afa8`): a candidate failing, not an upstream error.
- N-216 stage 3: "The stage 1 screen had omitted the affine-frame term" (numerics vs numerics); "The existing
  slab enclosure … is too loose on wide balls" (method limit).
- F-1, AD-*, AV-H1, D-series docs: audits.

# Appendix E. Swiss-watch evidence under the intent criterion: research notes

Read-only survey of `notes/theory/`, `notes/formalization/`, `notes/goals/`, `notes/reasoning/`, plus the
"Findings that change the plan" entries of `notes/implementation-plan.md` where a note points to them. Repository
at `3841fca0` (30 Nov 2026). Classification rule (user clarification): **intent**. Swiss-watch = the error surfaced
while an agent was trying to *advance* (prove the next theorem, state the next definition, instantiate on a real
candidate, build a certificate, plan the next step). Audit = work whose goal was to catch errors. "Earlier" refers to
`notes/audit/2026-11-30-verification-mechanisms-assessment.md` (main text, Appendix A "A*" items, Appendix B
numbered cases "B-n"). The assessment's repository state is `b49b380` (26 Nov 17:15); cases dated after it are new.

Lean names were checked with `grep -rlw` in `PlasmaLean/` unless marked otherwise.

---

### Group 1. An upstream definition, law or interface could not state or host the downstream object

### 1. Kernel transport law: `D ≥ D_min > 0` and a Neumann axis condition
- **Where/when:** `notes/implementation-plan.md` Phase 2 log, 20 Oct 2026; kernel docstring
  `PlasmaLean/Kernel/Transport.lean` "Kernel change (2026-10-20)". Fix `e647fdb0` (20 Oct).
- **Upstream:** `Kernel/Transport` `TransportLaws` (positive diffusivity floor, ∂ψT = 0 at the axis).
- **Intent when found:** building the M2 barrier instance on an exact flux geometry (progress).
- **How revealed:** instance impossible. Quote (plan, Phase 2):
  > The kernel's D ≥ D_min > 0 is incompatible with ψ ∝ r² coordinates. Phase 3 relaxes the kernel.
- **Fix:** `AxisKind` (regular / degenerate), `D ≥ 0`, `D(0) = 0` for a degenerate axis (in `Kernel/Transport.lean`).
- **Earlier class:** A1 (c). **Reclassify:** no change; fully swiss-watch.
- **Impact:** kernel law; same day; nothing downstream used the bad law.

### 2. Kernel K2: a temperature-independent diffusivity cannot host an ignited two-sided band (NEW)
- **Where/when:** N-6 `transport-mhd-coupling.md` §3.2 Findings 1–2 and §4 "K2 justification"; kernel docstring
  "Kernel change (2026-10-20, K2)"; commit `86772fa9` (20 Oct, Phase 5). Also plan Phase 1 finding ("With constant
  τ_E the 0-D model runs away above 30 keV, so the upper barriers need a confinement-degradation law").
- **Upstream:** the semilinear kernel law `D : ℝ → ℝ` (D(ψ) only), i.e. fixed χ.
- **Intent:** designing the "one consistent plasma" rung (G-1 + G-2 on one Solov'ev field): an ignited two-sided
  barrier band (progress).
- **How revealed:** the planned instance is impossible under the kernel; first by untrusted 1-D runs (Finding 1),
  then by an informal proof (Finding 2). Quotes (N-6):
  > **Finding 1 (runaway with fixed χ).** With a temperature-independent `χ(s)` (the present semilinear kernel), every
  > ignited configuration tried runs away to 90–220 keV.

  > An *ignited* two-sided band therefore needs a loss exponent `δ ≥ γ`, i.e. temperature-dependent transport.
- **Fix:** kernel `D : ℝ → ℝ → ℝ`, `dDT`, law `DT_deriv` (`Kernel/Transport.lean` K2 section). The note's Lean block
  names `ordered_pair_gain_bound` in `Theory/Transport/PowerBalance.lean`; **that name is not found** in `PlasmaLean/`
  (the file exists with other barrier lemmas).
- **Earlier class:** not listed. **Classify:** swiss-watch (partly: the kernel was not wrong, it was too narrow to
  state the physically relevant case; detection by numerics plus an informal proof, not a compile failure).
- **Impact:** a kernel change, recorded with a change record; enabled `solovev_one_plasma`.

### 3. `PoloidalAngle` about a fixed circle: no Dommaschk surface can satisfy `IotaOnTorus`
- **Where/when:** N-33 `dommaschk-kam-certificate.md` §2.2 (O3), "Update (31 October 2026): O3 resolved"; design
  commit `f17dd186`, fix `151d0f83` (both 31 Oct).
- **Upstream:** contract `Contract.PoloidalAngle` / `IotaOnTorus` (C1).
- **Intent:** design study for the KAM certificate of the actual candidate (progress). Quote:
  > **(O3) The contract cannot hold for any torus of this field: the poloidal angle needs a fixed
  > circle.**

  > - **Consequence.** `candidate_currentFreeTransform` is correct but its torus hypothesis is
  >   unreachable for this candidate.
- **How revealed:** planned instance impossible (grid search: at most 73 of 256 cross-sections share an interior point).
- **Fix:** `PoloidalAngle R z R₀ z₀ Θ` with `R₀ z₀ : ℝ → ℝ`; `poloidalAngle_const_iff`,
  `Sanity.AuditRefresh.wander_poloidalAngle`, `wander_not_poloidalAngle_const`, `twistTorus_not_iotaOnTorus` (all found;
  the fixtures live in `Sanity/AuditRefreshContract.lean`).
- **Earlier class:** A4 "(b) raised it, (c) escalated it". **Reclassify:** mixed. The audit (AR-L4, same day) saw the
  defect but rated it low; the design study is what showed it was a blocker. Count as swiss-watch for the severity.
- **Impact:** C1 for every non-planar-axis candidate unblocked; one day.

### 4. `FlowFieldG` had no dφ-component; N-33 §2.4 "no dφ-component" was false for the target
- **Where/when:** N-35 `kamflow-g-status.md` "Item 5"; N-33 "Update (31 October 2026): plan item 5 done; correction to
  §2.4"; commit `b1faabc7` (31 Oct).
- **Upstream:** the generalized KAM interface `FlowFieldG` and the design claim of N-33 §2.4.
- **Intent:** instantiating the interface for the Dommaschk field (progress). Quotes:
  > The instance `dkField : FlowFieldG` **cannot be built with the current interface**, because of
  > an obstruction proved in Lean (below).

  > The N-33 §2.4 remark "no dφ-component" is
  >   wrong for this candidate: it overlooked `⟨B_z⟩ = c₀`.
- **Fix:** field `Pcp` added; `no_primitive_without_dphi`, `no_flowFieldG` (`Design/DommaschkKamField.lean`); all
  `KamFlow*G` modules rebuilt unchanged.
- **Earlier class:** A10 (c); B-10 "(d) [c]". **Reclassify:** fully swiss-watch (B-10 should be c, not d).
- **Impact:** interface change; no downstream breakage.

### 5. C2 (`OmnigeneityContract F c κ`) was not tied to the physical field (AC-1)
- **Where/when:** N-34 `dommaschk-qs-defect.md` §5.1 "Contract gap"; commit `c159a5ef` (1 Nov); fix `5fb47ac1` (1 Nov).
- **Upstream:** clause C2 in `Theory/Contract/StellaratorContract`.
- **Intent:** "Beyond one torus: the path to C2" — planning C2 for the actual candidate (progress). Quote:
  > `Contract.OmnigeneityContract F c κ` is a statement about an arbitrary `F : BoozerField`. Nothing
  > ties `F` to the physical field.
- **Fix:** `BoozerModelOf` / `BoozerChart` required (found in `StellaratorContract.lean`, `Sanity/AuditContractC2.lean`);
  old predicate renamed `BoozerModelOmnigeneity` (commit message). The witness `constField_omnigeneityContract` quoted
  in N-34 is **no longer present** under that name (only `constField` in `Kinetic/BoozerGuidingCentre.lean`).
- **Earlier class:** main text swiss-watch; A5 "(c) by composition planning, partly (b)". **Reclassify:** fully
  swiss-watch by intent (the 31 Oct audit had only the weaker low item AR-L5).
- **Impact:** C2 claims withheld; contract strengthened in one day.

### 6. The AC-1 fix itself (`BoozerModelOf`) is unsatisfiable for the actual non-integrable field on any open region
- **Where/when:** N-34 §5.2, same note and day (1 Nov).
- **Upstream:** the proposed (and then adopted) exact-chart form of C2.
- **Intent:** assessing the route to C2 for the candidate (progress). Quote:
  > Between tori
  >   there are island chains, so `BoozerModelOf` is **unsatisfiable** for this field on any open
  >   region that contains a resonant surface.
- **Fix:** none to the definition; the plan changed to an approximate chart / surrogate (routes R1–R3); C2 marked
  "open (needs a Boozer chart, AC-1 now enforces this)". Later the band form (N-53, then N-213 `BandContract`) became
  the C2 route.
- **Earlier class:** not listed. **Classify:** partly swiss-watch (a downstream instance is impossible by design; the
  definition was adopted knowingly, so it is a scope finding rather than an error).
- **Impact:** redirected C2 from an exact Boozer chart to band/approximate statements.

### 7. Boozer guiding-centre orbits require the chart ψ > 0; existence for the original near-axis class cannot be proved
- **Where/when:** N-26 `orbit-existence.md` "B: what is open, and why"; commit `dd543df0` (30 Oct).
- **Upstream:** the orbit notion `BoozerGCOrbitOn` in Boozer coordinates (ψ > 0) used by `alpha_trapped_reactorQA*`.
- **Intent:** mixed. Triggered by audit MA-M1 (vacuity risk), but the obstruction surfaced while proving existence (a
  proof attempt aimed at discharging the hypothesis). Quote:
  > so no lower bound `ψ ≥ ψ_min > 0` holds for
  >     the class. The obstruction is the chart `ψ > 0` itself;
- **Fix:** none yet. Proposed route (iii), Cartesian near-axis coordinates, "a model-statement change; user decision".
  Compiled limits: `Dpsi_gt_psiStart`, `band_empty_of_ge`, `band_empty_Tav` (`Design/NearAxisQAExistenceFull.lean`).
- **Earlier class:** A9 / B-12 "(b) → (d)". **Reclassify:** partly swiss-watch (the definition-level cause was found by
  the proof attempt; the trigger was an audit).
- **Impact:** near-QA claims restated as "every supplied passing orbit that stays off the axis"; G-6 wording.

### 8. Exact matching-frame hypothesis of the shared-matrix proof cannot be discharged on real data (NEW)
- **Where/when:** N-107 `independent-signed-endpoint-frames.md`; commit `fa00ebd5` (25 Nov).
- **Upstream:** the shared-matrix method of N-105 (`shared-harmonic-endpoint-jacobians.md`), which assumed the archived
  backward frame is the exact reflection of the forward frame.
- **Intent:** extending the signed QA2R trace certificates (progress). Quote:
  > On q1r456 slab 129, the off-diagonal entry of the stored forward right frame has numerator $739106746475$, while the
  > reflected backward right frame has $739106746474$. [...] The mismatch defeats the exact matching-frame hypothesis in
  > the earlier shared-matrix proof.
- **Fix:** separate frames per direction, shared field evaluation (`Design/DommaschkSymmetricSections.lean`,
  `Design/DommaschkBackwardRectangle.lean`, both found).
- **Earlier class:** not listed. **Classify:** swiss-watch (hypothesis not dischargeable), minor; no false claim.
- **Impact:** method generalized; small.

### 9. The label statement of the wide-tube orbit theorem is not expressible in the band form (NEW, after b49b380)
- **Where/when:** N-216 `wide-tube-label-campaign.md` stage 5 caveats; commits `3153d3b8`, `34b7d503` (28 Nov).
- **Upstream:** `BandContract` / `BandSpec` (N-213), the adopted band form of C2.
- **Intent:** building the first formal `BandContract` instance for QA2R (progress). Quotes:
  > 2. **The excursion 1/8 is the size of the envelope cross-section** [...] The sharper content is the label
  > statement of stage 4, which is not expressible in the band form.

  > 1. **The support is defined through the reference population.** [...] so every support point is in the reference
  > and the fraction 1 holds by construction.
- **Fix:** none to the definition; "acceptance rule applied at review" adopted (commit `3b378a02`); instance
  `DommaschkWideTubeRows000Band.band_contract` (generated library; `BandContract` in `Theory/Contract/BandSpec.lean`
  and `Design/DommaschkTubeBand.lean` found) recorded as failing the acceptance rule.
- **Earlier class:** not covered (postdates the assessment). **Classify:** partly swiss-watch: it confirms (does not
  discover) the AW-H3 weakness and shows the clause is too coarse to state the actual result.
- **Impact:** BandContract adopted only with a review-time acceptance rule; C2 still open.

---

### Group 2. A later certificate or proof step contradicted an earlier claim

### 10. "80 × 64 suffices" (N-31 §26) compared the wrong norm
- **Where/when:** N-35 `kamflow-g-status.md` "Constants (item 7)"; N-31 §27; commit `e0278ce1` (1 Nov).
- **Intent:** transcribing the Lean constant chain for the KAM step (progress). Quote:
  > - **Correction to dommaschk-qa §26/§27.** The "13× at 80 × 64" compared the *sup* flow error with
  >   the required `e₀`. The KAM step needs the *weighted* norm `‖E‖_r`
- **Fix:** certification resolution 96 × 80 (margin 2e4–2e5); data regenerated.
- **Earlier class:** B-16 "(c) [e]". **Reclassify:** none; fully swiss-watch.

### 11. N-214: "label gradients are routine with the existing Jacobian certificates" (NEW, after b49b380)
- **Where/when:** N-215 `lipschitz-labels-and-backward-bounds.md` "Correction to N-214"; commit `59f0555a` (26 Nov 18:12).
- **Upstream:** N-214 item 1 of "What a usable certificate needs" and its first open question.
- **Intent:** proving the label-drift bound and planning the QA2R instance (progress). Quote:
  > N-214 said that certified label gradients are routine because "the variational matrices of the signed traces are
  > already enclosed by the campaign". That is wrong. Each slab certificate (`FieldBounds.quadratic`) is an **upper**
  > bound [...] A label is the map back to the section, so its Lipschitz constant needs the opposite inequality
- **Fix:** patch note N-215; theorems `Fields.LipschitzLabel.displacement_le`, `Kinetic.LabelDrift.lipschitz_displacement_le`
  (found); new campaign for backward (lower) log-norm bounds (N-216).
- **Classify:** swiss-watch (an earlier claim contradicted when the downstream instance was designed).
- **Impact:** a new certificate campaign (N-216 stage 2b).

### 12. N-215's "no Step record contains [the lower bound]" partly contradicted by N-216 stage 3 (NEW)
- **Where/when:** N-216 "Stage 3 scoping, 27 November 2026"; commit `1df4b42c` (27 Nov).
- **Intent:** scoping the wide-tube certificate (progress). Quote:
  > - **The lower bound is free.** The existing proof (`symmetric_bounds` in the generated Bounds modules) already has a
  > two-sided trace bound and discards the lower half
- **Fix:** reuse via `DommaschkJacobian.quadratic_le_of_trace` on negated entries (`quadratic_le_of_trace` found in
  `Design/DommaschkJacobianFirstBound.lean`; `symmetric_bounds` found in generated `DommaschkJacobian*Bounds.lean`).
- **Classify:** partly swiss-watch; ambiguous as an error (N-215 was literally right that no *record* stated it; the
  data had it). Low impact; it made the campaign cheaper.

### 13. N-216 stage-1 screen measured the wrong quantity (exact vs interpolated frame) (NEW)
- **Where/when:** N-216 stage 3 scoping (27 Nov, `1df4b42c`).
- **Upstream:** the stage-1 table of the same note (untrusted screen used to choose the tube radius).
- **Intent:** scoping the certificate format (progress). Quote:
  > - **Correction to the stage 1 table.** The screen used the exact variational frame. The certificate format
  > interpolates the frame affinely on each slab, which adds a term of about 0.02–0.04 to μ at any radius.
- **Fix:** radius 3·10⁻⁴ adopted, mean-value enclosure. **Classify:** swiss-watch (the shape of the downstream
  certificate exposed an upstream screen error; same pattern as case 10). Moderate impact (radius choice).

### 14. After-KAM plan: analyticity strip (0.8, 0.5) not attainable in the coil neighbourhood (NEW)
- **Where/when:** N-16 `coil-kam-status.md` "Findings that affect stages 2–4"; commit `3f7b0ed5` (21 Oct). Upstream N-13
  `after-kam.md` §0 item 2 and §2.2 (commit `4c662aeb`, 21 Oct).
- **Upstream:** N-13: "The coil-field composition along torus A is analytic on the (θ, ψ)-strip (0.8, 0.5)."
- **Intent:** building the coil-field KAM stage 1b (complexified coil field) (progress). Quote:
  > - The strip pair `(0.8, 0.5)` assumed in `after-kam.md` §2.4.5 is **not** attainable with this
  >     neighbourhood.
- **Fix:** plan with ρ′ ≈ 0.13 or anisotropic strips; Q-2 later blocked (`CoilKamCert` vacuous).
- **Classify:** swiss-watch (planning assumption contradicted by the formal neighbourhood; the mathematical claim may
  be true, but not with the formal objects). Impact: part of why coil KAM is blocked.

### 15. Oracle κ about 2× optimistic (mode truncation)
- **Where/when:** N-34 §3 "Findings" 1; commit `c159a5ef` (1 Nov). Quote:
  > So the oracle's κ column
  >    (N-31 §§21–24) is optimistic by about 2×.
- **Intent:** designing the certified QA defect (progress); method: float recomputation with more modes.
- **Earlier class:** B-17 "(f/e)". **Reclassify:** partly (intent says swiss-watch; method is an untrusted numerical
  check, which the narrow definition excludes). Small impact.

### 16. Oracle Diophantine constant γ₂ = 0.3646 refuted while building the Diophantine instance
- **Where/when:** N-33 "Update (31 October 2026): exact low small divisors"; commit `0408276f`.
  > - **Correction.** The oracle's high-mode constant 0.3646 is invalid; the true value is 0.364559 at
  >   k = 8. Use γ₂ = 0.3645.
- **Fix:** `dkOmegaA_split`, rejected fixture `dkOmegaA_not_split_high` (found, `Design/DommaschkKamDio.lean`).
- **Earlier class:** B-15 (e). **Reclassify:** partly swiss-watch (found while constructing the instance; detection by
  exact arithmetic against a float oracle). Small impact.

### 17. Generator bug: false bound emitted into `Mu3Adm`
- **Where/when:** plan l.1198 (25 Oct): "Mu3: az0 = 1629/10⁴ became 1623/10⁴, a false bound in `Mu3Adm`".
- **Earlier class:** B-13 / C3 (c). **Reclassify:** none; fully swiss-watch (kernel refused false data in a build).

### 18. Landreman family-1 extraction wrong (axis not planar)
- **Where/when:** N-12 `finite-beta-stellarator.md` §5 (20 Oct).
  > **Correction (2026-10-20, from the F1 formalization, `PlasmaLean/Design/LandremanEquilibrium.lean`):** [...] The
  > family-1 magnetic axis (2.19) is **not planar**: it has constant radius √(1−ε²) (`axis_nonplanar`)
- **Earlier class:** B-9 (d). **Reclassify:** partly. Intent was progress (defining the plasma region Ω_δ for F1), but
  the formalization was of the upstream object itself, which is closer to direct inspection.

---

### Group 3. A planned instance, composition or design step turned out impossible or degenerate

### 19. Pressure-step sign test (source §7 via N-44) impossible on torus A
- **Where/when:** N-55 `dommaschk-interface-obstruction.md`; commit `cf1d275a` (23 Nov).
- **Intent:** applying the test to the certified torus (progress, Q-31). Quote:
  > Retire this strict first-order test for A. C shows the same obstruction in the independent enclosure.
- **Lean:** `exists_obstruction_of_sign_change`, `exactTorusA_field_normalDerivative_obstruction` (found).
- **Earlier class:** B-11 "(d/e)". **Reclassify:** swiss-watch (planned step impossible), partly: no upstream claim was
  false; N-44 had said only that "the computable part is the sign test".
- **Impact:** C3 pressure-step route closed for A.

### 20. Narrow radial bracket 0.470–0.478 cannot be extended to the quarter turn
- **Where/when:** N-190 `opposite-section-excludes-pilot-action-strip.md` (`bd83e430`, 25 Nov); N-195, N-204 closeout
  (26 Nov); N-212 phase-dependent faces. N-185 had planned the full-period extension: "Applying the annulus theorem to
  that field requires continuity and the two oriented inequalities over a whole period."
- **Intent:** extending the local sector to a full period (progress). Quote (N-190):
  > At the established upper height [...] the original birth well on **every** radius \(0.470\le u\le0.478\) has action
  > above \(j_*+3/2000\) throughout \(|\phi-\pi/2|\le2^{-19}\) [...] Thus the prescribed level cannot pass through this
  > strip on the opposite sector.
- **Lean:** `DommaschkOppositeActionStrip.covers`, `strict_margins`, `excludes`, `moving_label_excluded`;
  `Certificates/PositiveSubwell.lean`; `Theory/Geometry/MovingRadialFaces.lean` (found).
- **Earlier class:** B-21 "(e) [c]", already noted as "a refuted plan". **Reclassify:** swiss-watch at plan level
  (partly; N-60 had already located the π/2 root at 0.456–0.464, so the obstruction was foreshadowed).

### 21. Change of mirror well / merging wells make the action jump
- **Where/when:** N-54 `dommaschk-mirror-screen.md` (23 Nov); N-59 `dommaschk-phase-faces.md` (`66d7da7d`, 23 Nov).
- **Upstream:** the action on "the connected mirror well containing the launch" assumed continuous across launches
  (N-54 item 2: "The derivation needs one continuously identified well at each height").
- **Intent:** screening and certifying a candidate strip (progress). Quotes:
  > On refining the launch, the turning point jumps by about 0.09 rad and the prescribed action lies in the gap between
  > two bounce classes. Retire this full-circle branch.

  > A second example merges two wells and gives a jump of at least 1/2 in the launch-connected action even though the
  > field strength is continuous.
- **Fix:** launch-connected first wells with strict caps (`MirrorActionEnvelope.exists_launchWell`,
  `LaunchWell.action_bounds`, `action_strictly_increases`, `launch_action_can_be_discontinuous`,
  `forbidden_caps_allow_infinite_bounce_time`; `ContinuousFirstWellAction.lean`).
- **Earlier class:** B-19 "(f → a)". **Reclassify:** partly swiss-watch: found during progress work, but by untrusted
  float refinement; the Lean counterexamples were then written to fix the definitions.

### 22. The certified QA2R sector is too small for a thermal band claim; the first-exit observation hypothesis cannot be met (NEW)
- **Where/when:** N-214 `label-drift-and-sector-scales.md`; commit `f7ba74b8` (26 Nov).
- **Upstream:** the plan in N-206/N-210 that the local sector plus a drift estimate leads to C2 (N-210: "Deriving the
  drift term for a physical guiding centre is the main conceptual step"); the first-exit hypothesis that exits are
  observed with phase within 2⁻¹⁹.
- **Intent:** supplying the drift estimate N-210 named (progress). Quote:
  > So a `BandContract` proved through the present sector would have a horizon near 10⁻⁹ s for thermal particles, which
  > is no better than the ballistic bound. **The local sector certificate cannot be the basis of a thermal C2 band.**
- **Lean:** `LabelDrift.label_hasDerivAt`, `rate_vacuum`, `abs_rate_vacuum_le`, `label_displacement_le` (found).
- **Classify:** partly swiss-watch: a plan was shown degenerate; untrusted numerics; the note says "a limit of the
  certificate's size, not evidence against confinement". **Impact:** large: redirected C2 to wide tubes (N-216) and
  averaged estimates.

### 23. Helical equilibrium as the G1+G2 rung is Mercier-unstable
- **Where/when:** plan Phase 4 (20 Oct, `29ccd0fe`):
  > - The helical equilibrium is MHD-unstable, so the Solov'ev family becomes the primary consistent G1+G2 rung
- **Lean:** `Design/HelicalMercier.lean` (file found).
- **Earlier class:** B5 (d). **Reclassify:** partly swiss-watch (a design assumption, not a stated claim, contradicted by
  the next certificate).

---

### Ambiguous or not qualifying (plan changed because a step was hard or a candidate failed a criterion; no upstream error)

- **A. Insufficient-bound negatives** (B-18): `crude_amplitude_exceeds_window`, `conserved_quantity_insufficient`
  (N-17; commit `621e5d4a` "re-anchored bound shown not to close"), `CoilKamCert` about 10⁹ against 10⁻³⁰ (N-16). The
  estimates were weak, not wrong. Keep as swiss-watch only if "weak upstream estimate" counts.
- **B. Pitch cell [1/8, 3/16] "node invalid"** (B-14; plan l.1186): "An artifact of the bound". Same remark.
- **C. Rational stellarator fails C2** (N-30, `fde7a645`, `6377afa8`, 30 Oct; `rationalStellarator_firstOrder_QA_defect`,
  `nonQA_fraction_quarter` found). N-9 never claimed QA; this is a candidate evaluated against a criterion, which led
  to the Dommaschk non-planar-axis route.
- **D. ln R potentials excluded** (N-31 §20): a pipeline limit forced a candidate restriction ("The ln R terms do not"
  fit), not an error.
- **E. Route barriers** (N-27 §5.4 route (iii) "proved barrier"; N-10 §2.4 radii polynomial cannot replace KAM): route
  assessments.
- **F. `not_C1_iotaMin_A` / `not_nested_C1_quarter`:** 6/25 was used for torus C; the plan already used 0.2386 for A.
- **G. AF-1 embeddedness** (N-42, N-48): found in a source assessment, so audit/external, not swiss-watch.
- **H. Band-form vacuity AW-H3:** audit. No progress note noticed it before 25 Nov. N-216 (case 9) later confirmed it.
- **I. "14 Oct obstruction"** (N-8 `guiding-centre-averaging.md`, "What failed before was the parameter choice"):
  pre-repository; insufficient record.

### Count

- Fully swiss-watch: cases 1, 2*, 3 (mixed), 4, 5, 10, 11, 13, 14, 17 → 10 (*2 partly in method).
- Partly swiss-watch: 6, 7, 8, 9, 12, 15, 16, 18, 19, 20, 21, 22, 23 → 13.
- Ambiguous / not qualifying: A–I → 9.
- New relative to the assessment: 2, 6, 8, 9, 11, 12, 13, 14, 22 (9 cases; 9, 11, 12, 13 postdate `b49b380`).
