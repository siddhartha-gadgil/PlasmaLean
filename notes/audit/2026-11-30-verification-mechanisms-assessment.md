# What caught the mistakes: proof challenges, small kernel and swiss-watch verification in practice, 30 November 2026

| Item | Value |
| --- | --- |
| Question | To what extent did the LeanTheory mechanisms (proof challenges, a small kernel, swiss-watch verification) catch mistakes in practice, and where did formalization in Lean reveal mathematical mistakes? |
| Sources | `git log` (492 commits, 10 October – 26 November 2026); the nine audit records in `notes/audit/`; `notes/implementation-plan.md` (§1 corrections, RG.4, dated logs); `notes/formalization/00-model-contracts.md`; the research notes in `notes/theory/`; `PlasmaLean/Sanity/`; the ten Claude Code session transcripts of the laptop and five Codex sessions |
| Method | three independent read-only reviews (git history and audits; notes; transcripts), merged by the lead; the cited commits and Lean declarations were checked to exist |
| Caveat | the session transcripts are laptop coordination sessions (status, builds, audits, source assessments). Most Lean development ran on the workstation, so development-time episodes are known only through commits, notes and audit records |
| Repository state | `b49b380` (26 November 2026) |

## Summary

About 40 distinct cases were found where something was wrong and later corrected. **No compiled
theorem was ever false:** all nine audits report no false or vacuous exported theorem. The errors
were in definitions, contract clauses and prose: definitions that were vacuous or too strict,
clauses that could be met trivially, and prose that overstated what Lean proved. Most survived
between a few hours and 10 days; the website's invented declarations survived 18 days and the
vacuity of C2 more than three weeks.

| Detection mechanism | Cases | Verdict |
| --- | --- | --- |
| Adversarial audit by independent agents, confirmed with a compiled counterexample | ~20 | the main mechanism |
| Swiss-watch: a downstream instance or proof turned out impossible | ~6 | real, at contact with real objects |
| Formalizing an informal claim refuted it | ~6 | reliable on notes |
| Certified numerics overturned untrusted numerics | ~3 | stopped false data at no cost |
| Checks outside Lean (sympy, float refinement, literature) | ~6 | mostly on sources and screens |
| A sanity theorem already written by the author raised the alarm | 0 clear cases | see "Proof challenges" |

## Proof challenges: decisive when adversarial, weak when routine

Routine, author-written sanity theorems never raised an alarm, and several gave false confidence:

- `quadratic_guidingCentreBand` was added as a verified positive fixture of the band form of C2;
  it is the witness that the clause had no content (AW-H3, 25 November).
- The only non-vacuity witness of "3.5 MeV alphas confined forever" was an alpha at rest (MA-M2).
- The differential-form sanity checks of 16 November were circular (AD-M2).
- `landau_not_symplectic` could not detect the sign error in the magnetic form (AV-H1).

Adversarial proof challenges were the decisive tool: an independent auditor constructs a witness
that a definition should reject, and Lean accepts it. Examples: `netToroidalCurrent_pinch` (the
C1 current clause was vacuous, AR-H1), `inconsistentPlasma_physical` (the plasma law accepted a
contradictory composition, F-1), `constField_omnigeneityContract` (C2 was not tied to the physical
field, AC-1), and the Dirac-mass witness of AW-H3. Afterwards they become the regression locks
(`uniform_plus_sign_fails`, `dirac_not_admissible`, …). The value lies in who writes the challenge
and with what intent, not in the presence of a sanity triad.

## Small kernel: held up; the errors lived one layer above it

Only two kernel corrections, both found quickly:

- **Transport law too strong** (`9d1460c` → `e647fdb`, 20 October, same day): `D ≥ D_min > 0` and a
  Neumann axis condition fail for ψ ∝ r², where D(0) = 0 and the axis is an outflow boundary. The
  first real-geometry instance could not be built (a swiss-watch catch).
- **Plasma composition** (F-1, fixed in `2a59520`, 30 October): fuel fraction 1 with Z_eff = 2
  counted as physical. Found by the strict kernel audit after 10 days; no numbers changed.

The defects lived in the contract predicates (C1, C2, the band form), which define the meaning of
the project's claims just as much as the kernel does, but were not treated as kernel until audits
caught them. **Lesson: contract predicates are de facto kernel and need the same small-and-inspected
treatment.**

## Swiss-watch verification: real at contact with real objects; blind to vacuity

Cases where a downstream step failed and exposed an upstream error:

- The kernel's axis condition, exposed by the first real geometry (above).
- `PoloidalAngle` with a fixed reference point: no Dommaschk surface could satisfy `IotaOnTorus`.
  The audit had rated it low (AR-L4); the design study escalated it the same day (`f17dd18`).
- C2 detached from the physical field (AC-1, fixed in `5fb47ac`), found while planning C2 for the
  actual candidate.
- `no_flowFieldG`: the KAM interface could not represent the target field, contradicting design
  note N-33; the interface was widened and existing modules built unchanged.
- The kernel refusing false generated data: a generator bug turned 1629/10⁴ into 1623/10⁴; the
  Lean check failed (`b0ecc27`), and the fix validates every emitted bound exactly (`9f20af1`).
- Exact budgets exposing a wrong norm: "80 × 64 suffices" compared the sup error, not the weighted
  norm the KAM step needs; the resolution moved to 96 × 80.

But **vacuity does not jam the watch**: a clause anything satisfies turns freely. C1 and C2 were
each satisfiable by objects that could never be a common witness, and nothing failed until someone
composed them with a real candidate or read them adversarially. This is the main blind spot.

## Where formalization revealed mathematical mistakes

Caught at first contact with Lean, before reaching a theorem statement:

- Relative-entropy dissipation identity of a colleague's note: false for non-constant T*
  (`old_identity_false`, exact counterexample); gate E6 restated.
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

Certified numerics: the oracle's Diophantine constant γ₂ = 0.3646 was refuted
(`dkOmegaA_not_split_high`; the true value is 0.364559); the oracle's κ values were about 2×
optimistic.

## Failures and limits

- **Errors survived audits.** C2's only field instance was vacuous for more than three weeks across
  two audits (AV-M7); AC-1 and AR-L4 were underrated; the band form passed the 23 November audit.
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

In practice the reliable pattern was **independent adversarial reading plus a compiled witness,
then a regression theorem**. Swiss-watch failures caught definitions that were too strict, and
false data, at first contact with real objects. Lean refuted informal mathematics cleanly. Neither
catches vacuous definitions; only an adversarial audit does. Recommendations: treat contract
predicates as kernel; require each sanity "instance" to be checked adversarially for vacuity (a
positive fixture with a point mass, a zero field, an existential horizon or a free choice of the
quantity being measured is a warning sign); and compose each new clause with the actual candidate
early.

---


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
