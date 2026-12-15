# Assessment: "Optimised stellarators with a positive radial electric field" (Helander et al. 2024)

*Pointer (15 December 2026):* [N-220](plasmalean-proofs-assessment.md): for real-analytic single wells, equal shallow actions force equal actions at all heights, so the shallow-only construction of §3 needs non-analytic or multi-well data. A smooth realisation exists but carries current.

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-217` |
| Title | Source assessment of Helander, Goodman, Beidler, Kuczyński and Smith, "Optimised stellarators with a positive radial electric field" |
| Kind | source assessment |
| Addresses | `G-10` (C2), `G-2` (C5), `Q-21`, `Q-35`; new `Q-37`, `Q-38` |
| Depends on | N-72 (`MirrorSublevelAction.action_eq_of_sublevels`, `action_eq_integral_sublevel`); N-53, N-213 (`Contract.GuidingCentreBand`, `Contract.BandContract`); `Kinetic.Omnigeneity` (`OmnigenousOn`, `ApproxOmnigenousOn`) |
| Dependency requirement | the compiled one-way action and its layer-cake form (N-72), to compare with the source's Abel-inversion argument; the static zero-electric-field Littlejohn model of the band form, to compare with the source's ambipolar field |
| Produces | extraction table (26 claims); checks (two scripts); questions Q-37, Q-38; remarks on the G-10 and G-2 rows |
| Difficulty | routine (assessment) |
| Status | assessment complete: 26 claims, 9 checked and correct (one typo in an intermediate formula), 0 incorrect, 17 unverified |
| Lean evidence | none new; the comparison uses `MirrorSublevelAction.action_eq_of_sublevels` and `action_eq_integral_sublevel` (default build) |
| Audit evidence | not audited |
| Last updated | 4 December 2026: created |

## Provenance

- **Source:** `sources/Hellander-Optimize.pdf` (file name as supplied), P. Helander, A. G. Goodman,
  C. D. Beidler, M. Kuczyński, H. M. Smith, "Optimised stellarators with a positive radial
  electric field", arXiv:2405.07085v2 [physics.plasm-ph], 29 May 2024, "under consideration for
  publication in J. Plasma Phys.", 17 pages.
- **SHA-256:** `1e3f8ccc9caaf8037554b4394210caa137b276fa9ec52ec485ae24b2fd7e174f`.
- **Supplied by** the user, committed on 4 December 2026 (`b1d23a3`). Read in full (17 pages,
  including references); figures read from the rendering, no unreadable parts.

## Summary of the source

Neoclassical transport in a non-quasisymmetric stellarator is not intrinsically ambipolar, so the
radial electric field E_r is set by neoclassical transport. Usually the ion root (E_r < 0) holds
and drives highly charged impurities into the core. The paper argues that a positive E_r (the
electron root) can be made accessible at T_e ≈ T_i, as in a reactor, by optimising so that
**shallowly trapped** ions are well confined (small √ν coefficient c_√ν) while the effective
ripple ε_eff is not made too small. It re-derives the Cary–Shasharina omnigeneity criterion by
Abel inversion, shows by the same method that shallowly trapped orbits can be omnigenous while
deeply trapped ones are not, argues for a turbulent transport barrier at the root transition, and
presents a numerically optimised quasi-isodynamic configuration with an electron root out to
r/a ≈ 0.45 in NTSS reactor simulations.

## Extraction table

| # | Claim | Locator | Kind | Model, hypotheses, units | Relevance |
| --- | --- | --- | --- | --- | --- |
| S-1 | Classical impurity profile n_Z(r)/n_Z(0) = (n_i/n_i(0))^Z (T_i(0)/T_i)^{Z/2−1}: high-Z impurities accumulate unless T_i is steep | (1.1) | published (cited) | single impurity species, classical collisional transport | C5 (G-2) |
| S-2 | Flux law Γ_σ = −D_σ n_σ (d ln n_σ/dr − e_σ E_r/T_σ + δ_σ d ln T_σ/dr) | §1 | model (cited) | low collisionality, local neoclassical | C2, C5 |
| S-3 | Electron 1/ν diffusion D_e ~ ε_eff^{3/2} v_de²/ν_e | (2.1) | formal scaling (cited) | 1/ν regime | C2 (ε_eff, Q-21) |
| S-4 | Neoclassical/turbulent ratio ~ ε_eff^{3/2} τ^{7/2}/(M^{1/2} ν_*) ≲ 1 | (2.2) | formal scaling | gyro-Bohm turbulence, τ = T_e/T_i, M = m_i/m_e | C2 threshold |
| S-5 | Ion √ν diffusion with c_√ν = (b_10/ε_t)² in a classical stellarator; ω_E = \|E_r\|/(rB) | (2.3) | formal scaling (cited) | √ν regime, log factor dropped | C2 |
| S-6 | Banana-regime lower bound D_i ~ c_ban ν_i ρ_i², attained by exact omnigeneity | (2.4) | formal scaling (cited) | | C2 |
| S-7 | Neoclassical transport is intrinsically ambipolar only for quasisymmetry; turbulence is intrinsically ambipolar to leading order | §2.2 | published (cited) | gyrokinetic ordering | Q-38 |
| S-8 | E_r is set by neoclassical transport unless D_e^{1/ν} ≲ ρ_* D_gB | §2.2 | formal argument | | Q-38 |
| S-9 | Up to three ambipolar roots; the middle one is unstable (∂J_r/∂E_r < 0) | §2.3, footnote | published (cited) | | Q-38 |
| S-10 | Ambipolarity gives eE_r/T_e = [1 + η_iδ_i − (1 + η_eδ_e)x] / (x + τ) · d ln n/dr, x = D_e/D_i; for n′ < 0, E_r > 0 iff x > (1 + η_iδ_i)/(1 + η_eδ_e) | §2.3 | formal derivation | δ_e = 7/2, δ_i = 5/4; needs x + τ > 0 and **1 + η_eδ_e > 0** (not stated) | Q-38 |
| S-11 | Electron-root threshold τ ≳ τ_* = M^{1/7} c_√ν^{2/7} (ν_{*i}/(ε_eff ρ_{*i}))^{3/7}; M^{1/7} ≈ 3 | (2.5) | formal scaling | x ≳ 1, r ~ a, log factor dropped | C2/C5 |
| S-12 | An electron root is possible at τ = 1 if c_√ν/ε_eff^{3/2} is small | §2.3 | formal consequence | | C2 design target |
| S-13 | With banana-regime ions, τ > c_ban^{2/7} M^{1/7} ν_{*i}^{4/7}/ε_eff^{3/7} | §2.3 | formal scaling | | C2 |
| S-14 | Bounce drift Δψ = (1/q) ∂J/∂α with J = ∫ m v_∥ dl = √(2mE) ∫ √(1 − B/y) dl, y = E/μ | (3.1)–(3.2) | published (cited) | Boozer coordinates, B = ∇ψ × ∇α | C2; N-72 action |
| S-15 | Omnigeneity (∂J/∂α = 0 for all y ∈ [B_min, B_max]) ⇔ ∂F/∂α = 0, F = Σ\|∂B/∂l\|^{-1} over the two bounce points (Cary–Shasharina, by Abel inversion); hence the length between bounce points at each y is the same on every field line | (3.3)–(3.6) | published theorem (Cary & Shasharina 1997), re-derived | single trapping well per field line, B smooth with simple bounce points | C2; converse of N-72 → **Q-37 (a)** |
| S-16 | If only deeply trapped orbits (y ≤ B_1) are omnigenous, (3.6) holds on [B_min, B_1] only | §3.2 | formal calculation | | Q-37 (b) |
| S-17 | If shallowly trapped orbits are omnigenous and deep ones are not, (3.7) solves the y-derivative equation (3.4) on y > B_1, and the J-defect ∂_α∫_{B_min}^{y} F √(y−B) dB is constant in y, equal to its value at B_1 | (3.7) and the following display | formal calculation ("straightforward, though slightly tedious") | Abel inversion on [B_1, y] | Q-37 (b) |
| S-18 | Choosing ∂F/∂α constant = −(3/2)(B_2−B_1)^{-3/2} ∂_α∫_{B_min}^{B_1} F √(B_2−x) dx on [B_1, B_2] (and continuing by (3.7) from B_2) makes every orbit with y ≥ B_2 omnigenous | §3.2, p. 9 | formal calculation | works at the level of F; realizability by a magnetic field not shown; very shallow orbits cannot be exactly omnigenous (footnote) | Q-37 (b) |
| S-19 | Hence fields with better confinement of shallowly than of deeply trapped ions exist, lowering τ_* to ≤ 1 | §3.2, §6 | proposal | via (2.5) | C2 design |
| S-20 | E×B shear suppresses turbulence in a transition layer of width w ≲ ρ_i/α, raising core T by ΔT/T ≲ ρ_i/(αL_⊥) | §4, (4.1) | formal estimate | Waltz criterion, γ_max = αv_Ti/L_⊥ | C5 |
| S-21 | Optimisation method: modified QI target f_QI with p_y, j_max, p_J; coil target of Kappel et al. | (5.1) | definition / method | simsopt, VMEC | design route |
| S-22 | The configuration has ε_eff from 0.004 (axis) to 0.025 (edge); no alpha losses from half radius in 0.2 s at B = 5.4 T and a > 60 cm | §5.1, Fig. 1 | numerical observation | collisionless orbit following | G-6 |
| S-23 | Reactor scaling: volume 1450 m³, R = 20.13 m, a = 1.91 m, B_0 = 5.4 T | §5.2 | definition | | C5 |
| S-24 | NTSS: electron root to r/a ≈ 0.45–0.5 at n_DT(0) = 1.05·10²⁰ m⁻³; ⟨β⟩ = 3.87 %; τ_E = 1.71 s vs ISS04 1.65 s; P_α = 600 MW | §5.2, Fig. 2 | numerical observation | 1-D transport, DKES coefficients, χ^turb tuned, χ/D = 7.5 | C5 |
| S-25 | Three roots coexist in the core; the diffusive E_r model shows hysteresis, and the root depends on history | §5.2 | numerical observation | | Q-38 |
| S-26 | An exactly omnigenous field would not reach the electron root; ε_eff need not be extremely small; two advantages (no impurity accumulation, a transport barrier) | §6 | proposal | | G-10, G-2 |

The source separates its own derivations (S-10–S-13, S-16–S-20) from cited results (S-1–S-9,
S-14, S-15) and from simulation (S-22–S-25). Its own caveats: the scalings neglect logarithmic
factors and treat minor radius, gradient length and curvature radius as comparable; the very
shallowly trapped particles cannot be exactly omnigenous; the transport barrier cannot be
predicted quantitatively; turbulence simulations are needed.

## Checks

Scripts in `scripts/helander_source/` (untrusted; `.venv-ws`, run with `python -I`).

| Check | Claim | Result |
| --- | --- | --- |
| `check_ambipolarity.py`: solve the ambipolarity equation symbolically | S-10 | **correct**. The positivity criterion needs `1 + η_eδ_e > 0` and `x + τ > 0`, which the source does not state |
| same script: x = D_e/D_i from (2.1), (2.3) with ω_E ~ ρ_* v_T/a; solve x = 1 | S-11 | **correct**: reproduces τ_* exactly; M^{1/7} = 2.93 for hydrogen, 3.34 for a D–T mixture (m_i = 2.5 m_p) |
| by hand: D_e/D_gB | S-4 | correct |
| by hand: banana-regime threshold | S-13 | correct |
| `check_partial_omnigeneity.py` (a): the integral ∫_{B_1}^{y} dx/√((y−x)(x−B)) | intermediate step of S-17 | **typo**: the printed value π − 2 arctan √((B_1−B)/(y−B)) is wrong (residuals −0.24, −0.017); the correct value is π − 2 arctan √((B_1−B)/(y−**B_1**)) (residual 10⁻¹⁷). Its y-derivative gives exactly the kernel of (3.7), so (3.7) is unaffected |
| same script (b), (c): (3.7) with a smooth deep defect | S-17 | **correct**: (3.4) residual ~10⁻¹⁹ at y = 1.4, 1.8, 2.5; J-defect constant = its value at B_1 to 10 digits |
| same script (d): the B_2 construction continued by (3.7) from B_2 | S-18 | **correct**: J-defect 10⁻³⁴ at B_2 and ~10⁻¹⁹ for y > B_2 (the quadrature must be split at the jump of ∂F/∂α at B_1) |
| by hand: Waltz criterion with E_r ~ T_i/(eL_⊥) | S-20 | correct (order of magnitude) |
| 2π²Ra² | S-23 | 1449.6 m³, correct |

Not checked: the cited results S-1–S-3, S-5–S-9, S-14, S-15 (S-15 only against Lean, below); the
optimisation and simulations S-21, S-22, S-24, S-25; the proposals S-12, S-19, S-26.

## Comparison with the project

- **S-14/S-15 and N-72.** Up to normalization the source's J is the project's one-way action:
  J_source = √(2mμ) ∫ √(y − B) dl = √(mμ) · `MirrorHeightAction.action` at height h = y (the
  project uses ∫ √(2(h − B)) dl; the same factor as audit item AW-L9). N-72 proves, in layer-cake form `action_eq_integral_sublevel`, that the action
  is determined by the sublevel arclength L(b) = |{B ≤ b}|, and `action_eq_of_sublevels`: equal
  sublevel lengths give equal actions. The Cary–Shasharina consequence ("the distance between
  bounce points at each y is the same on all field lines") is the **converse**: equal actions at
  all heights force equal sublevel lengths. In the layer-cake form,
  J(h) = ∫_{b₀}^{h} L(b) (2(h − b))^{-1/2} db is an Abel transform of L, and the converse is Abel
  injectivity. It is not in Lean: **Q-37 (a)**. The source's L is the sum over the two branches
  of one well, matching N-72's sublevel measure of one well.
- **S-16–S-19 and the band form.** Partial omnigeneity over a height band [B_2, B_max] is a
  statement about a band of heights, as in the project's first-well work at prescribed heights
  (N-205, N-216). It is consistent with the project's experience that the action of merging wells
  jumps (`launch_action_can_be_discontinuous`): the source's construction assumes one well per
  field line. Recorded as **Q-37 (b)**. Realizability by an actual field is not shown.
- **S-7–S-10, S-25 and the band form of C2.** `GuidingCentreBand` and `BandContract` use the
  static Littlejohn model with **zero electric field** (module docstring of
  `Theory/Contract/TrappedBirthBand.lean`). For thermal particles the E×B drift is of the same
  order as the magnetic drift (both ~ ρ_* v_T with E_r ~ T/(ea), S-11), and E_r is set by
  neoclassical ambipolarity (S-8). For a potential Φ(ψ) the E×B drift is tangent to flux surfaces,
  so the radial drift rate is unchanged, but energy is no longer conserved (H includes qΦ), the
  turning points and the precession change, and resonances can appear. Recorded as **Q-38**. The
  project already has Lorentz and Hamiltonian theory with electric fields (N-48:
  `lorentzOrbit_hamilton`, the E × B drift orbit), but no guiding-centre band statement with Φ.
- **S-26, S-12 and the C2 threshold.** G-10 states C2 as vanishing or bounded bounce-averaged
  drift, "or ε_eff ≤ ε_max (e.g. the W7-X level of about 1 %)". The source argues that exact
  omnigeneity is undesirable for a reactor that should reach the electron root, and presents an
  attractive design with ε_eff up to 2.5 % at the edge. A C2 threshold should therefore be set from
  the C5 requirements (impurity control, energy confinement), not fixed at a W7-X value. ε_eff is
  still not defined in Lean (`StellaratorContract`, "Not covered (open)").
- **S-1, S-2 and C5.** The C5 contract and the kernel's plasma composition (`PhysicalPlasma`,
  F-1) treat the impurity content as a given constant. Neoclassical impurity accumulation in the
  ion root can change it over the operating interval and extinguish the plasma by radiation. C5 on
  a stellarator candidate needs either a stated impurity-transport assumption or the electron root.
- **No contradiction** with a compiled theorem was found.

## Techniques

- **Abel inversion** (S-15–S-18): an equation ∫_a^y f(x)(y − x)^{-1/2} dx = g(y) is inverted by
  f = π⁻¹ d/dy ∫_a^y g(x)(y − x)^{-1/2} dx; injectivity follows from the composition identity
  ∫_x^y (t − x)^{-1/2} (y − t)^{-1/2} dt = π (a Beta integral) and Fubini. This is the technique
  for Q-37 (a). It is not yet in the technique registry (`plasmalean-proof-techniques`); it fits
  under "universal properties / integral transforms" or as a new entry.
- **Scaling balance** (S-4, S-11, S-13): equate two diffusion coefficients with power-law
  dependences and solve for the threshold parameter. Untrusted until the coefficients are
  theorems.

## Stress tests

- S-10, positivity criterion: **needs_extra_hypotheses** (1 + η_eδ_e > 0, x + τ > 0). With
  η_e < −2/7 (an electron temperature profile rising outward relative to density) the inequality
  reverses.
- S-18, extension to y ≥ B_2: **plausible** as a statement about F; **open** as a statement about
  magnetic fields (realizability of F with the required α-dependence by a field with nested
  surfaces).
- S-26, "an exactly omnigenous field would not meet the requirements": **plausible** within the
  scaling model (c_√ν and ε_eff both vanish); depends on S-11, which neglects the banana-regime
  floor (S-13).

## Verdict

A careful physics paper. Its explicit derivations are correct apart from one typo in an
intermediate formula and an unstated sign condition in the root criterion; its central technical
idea (Abel inversion for partial omnigeneity) checks numerically. The simulations are unverified
here. For the project it supplies a Lean-ready converse of N-72 (Q-37), identifies a modelling gap
in the band form of C2 for thermal particles (zero electric field, Q-38), and argues that the C2
threshold must come from C5 rather than from a fixed ε_eff.

## Changes to the graph

| Source item | Note | Class | Result |
| --- | --- | --- | --- |
| Whole source | — | — | this note, N-217 |
| S-15 converse | N-72 | wholly implemented | pointer to Q-37 (bookkeeping) |
| S-15, S-16–S-18 | — | — | new Q-37 |
| S-7–S-10, S-25 | N-213, N-216 | implemented | pointers to Q-38 (bookkeeping) |
| S-7–S-10 | — | — | new Q-38 |
| S-26, S-12 | G-10 row | registry | remark on the ε_eff threshold |
| S-1, S-2 | G-2 row | registry | remark on impurity accumulation |
| S-20–S-25 | — | — | no change (no project route uses them) |
