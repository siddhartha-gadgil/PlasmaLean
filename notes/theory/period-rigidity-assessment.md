# Assessment: "Period integrals and the rigidity of vacuum quasisymmetry", and the rank identity in Lean

*Pointer (15 December 2026):* [N-220](plasmalean-proofs-assessment.md) assesses a source combining `VacuumField.rank_dense` with exact action equality on tori (no positive-volume union of such tori in an exterior vacuum). It also gives a regional r² lower bound for the weak-QS residuals, with the QA2R constant 5·10⁻¹⁵ (unverified).

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-219` |
| Title | Source assessment of the period-rigidity research note (12 December 2026); the rank identity of weak quasisymmetry, exact and quantitative, in Lean |
| Kind | source assessment; formalization |
| Addresses | `G-10` (C2), `G-1` (C1), `Q-16`, `Q-25` (d), `Q-24`; new `Q-40` |
| Depends on | N-27 (`WeakQS`), N-48 (`WeakQS.lieBracket_eq_zero`), N-32/Q-25 (strong-QS jet obstruction), N-213, N-217, N-218 |
| Dependency requirement | the compiled weak-QS definition and the commutator `[ξ, B] = 0` (default build) |
| Produces | `Theory/Fields/ExteriorRigidity`, `ExteriorTorus`, `StrongToWeak`, `RankJet`, `RankSharp`, `Design/DommaschkQA2RJet` (default build), `Theory/Fields/ExteriorRigidityFull`, `Design/DommaschkQA2RRank` (on demand), `Theory/Fields/QSRankIdentity`, `Theory/Fields/QSAxisObstruction`, `Sanity/QSRankIdentity`, `Sanity/QSAxisObstruction` (default build); an assessment of the C1–C5 changes since 25 November; Q-40 |
| Difficulty | routine (rank identity, quantitative bound); research (the exterior theorem, Q-40) |
| Status | assessment complete; rank identity and its quantitative form **verified**; **the exterior theorem (§10–16) verified** (Q-40): a decaying vacuum field, weakly quasisymmetric on one open set, has `[K, B] = 0` and `K · B = 0` for a rotation generator `K` (`VacuumField.exterior_rigidity`, on demand through the pole-test certificate; `VacuumField.exterior_rigidity_of_poleTest` in the default build); second half (symmetry ⇒ no regular axis) **verified**; all falsification tests passed |
| Lean evidence | `VacuumField.exterior_iota_zero`, `VacuumField.rank_rigidity`, `VacuumField.rank_dense`, `PoleJet.iota_eq_zero_of_rotation`, `QSLinear.strong_to_weak`, `DommaschkQA2R.rank_interval`, `DommaschkQA2R.no_QA2R_patch`, `DommaschkQA2R.no_QA2R_strong_patch`, `DommaschkQA2R.sharp_value`, `DommaschkQA2R.sharp_interval`, `DommaschkQA2R.qa2r_separation`, `DommaschkQA2R.field_eq_paper`; `VacuumField.exterior_rigidity`, `VacuumField.exterior_rigidity_of_poleTest`, `PoleJet.series_data`, `PoleJet.translate_mpole`, `PoleJet.exists_correction`, `PoleJet.eqvZ_all`, `PoleJet.invZ_all`, `PoleJet.inner_K_Bf`, `PoleJet.lieBracket_of_eqv`, `PoleJet.pole_zero_of_snd`; `VacuumField.leading_axisymmetric`, `VacuumField.leading_null_cone`, `NullCone.exists_axis`, `NullCone.rootMultiplicity_eq`, `NullCone.fourteen`, `NullCone.odeW_eq_zero`, `NullCone.eq_zero_of_Nc`, `NullCone.cross_u_w`, `NullCone.eval_Zp_eq_zero`; `VacuumField.rankForm_eq_zero_of_weakQS`, `VacuumField.lieBracket_eq_zero_of_eventually`, `VacuumField.inner_eq_zero_of_eventually`, `VacuumField.analyticOnNhd` (via TauCeti); `QSRank.generator_parallel`, `QSRank.gradient_ne_zero_of_weakQS`, `QSRank.hessian_rank_le_one` (sanity `instance_hypotheses`, `instance_hessian`); `WeakQS.rankForm_eq_zero`, `QSRank.not_weakQS_of_rankForm_ne_zero`, `QSRank.abs_rankForm_mul_norm_le`, `QSRank.abs_rankForm_mul_norm_le_max`, `QSRank.along_sub_along`, `QSRank.along_xi_p_eq`, `QSRank.tripleDet_smul`; sanity `rankForm_diag`, `rankForm_axisymmetric`, `rankForm_witness`, `not_weakQS_witness`, `witness_defect_ge_half`, `diag_fieldDiv`, `diag_fieldCurl` (default build, standard axioms) |
| Audit evidence | not audited |
| Last updated | 14 December 2026: created 12 December; Q-40 steps 7–8 (pole test); Q-40 completed (link (B) and assembly (E)); consequences (no transform on tori in D, density, strong ⇒ weak, the QA2R field) |

## 1. The C1–C5 conditions now (what changed since 25 November)

No Lean definition of C1–C5 changed after N-213 (`BandSpec`, 25 November). What changed is the
target of the conditions, in four steps, each weakening what a candidate must show:

| Date | Change | Effect |
| --- | --- | --- |
| 25–28 Nov (N-213, user decision) | `BandContract` adopted as the band form of C2, with an acceptance rule (horizon against the bounce time, excursion against the orbit width, support independent of the trapped population) | C2 can be met by **finite-time** confinement of a **stated fraction** of a population; neither omnigeneity nor quasisymmetry is required |
| 4 Dec (N-217, Helander et al.) | remarks on G-10 and G-2: an ε_eff threshold for C2 should come from C5, not a fixed W7-X value; exact omnigeneity may even be undesirable (electron root) | the chart form of C2 is no longer the natural target |
| 9 Dec (N-218, helical mirror) | informal construction: a coil-generated Euclidean vacuum field with nested tori and twist (C1) and a localized population capturing at least c ε⁵ (three helices: c ε³) of a Maxwellian over finitely many bounces (Q-39) | a C2-type claim for a small population over a finite number of bounces, with no symmetry at all |
| — | C1 (embedded tori with \|ι\| ≥ ι_min and bounded current), C3, C4, C5 | unchanged |

Consequence for this source: **no clause of C1–C5 requires exact quasisymmetry.** Exact QS
enters only as a sufficient route to C2 (the Q-23 bridge, QS ⇒ omnigeneity), and the chart form
of C2 was already found unsatisfiable on any open region containing a resonant surface of a
non-integrable field (N-34, 1 November).

## 2. Provenance and summary of the source

- **Source:** `sources/period-rigidity.pdf`, "Period integrals and the rigidity of vacuum
  quasisymmetry", research draft, 12 December 2026, author "Research note", 23 pages; committed
  by the user (`f6ef3c5`). SHA-256 `b09ff3d8e0b4f4c4b7d55a1f932a7d6ca5ea4a20649600b5a4de970ac6b32a8e`.
  Read in full. Its scripts (`periods.py`, `exterior.py`, `cartesian.py`, `wire.py`) are not
  included and were not run.
- **Main claims.**
  1. (§1) **Rank identity.** Exact weak quasisymmetry (B × u = ∇ψ, ∇·u = 0, u(|B|²) = 0, u ≢ 0)
     of a vacuum field on an open set forces R(B) = dq ∧ dp ∧ dw = 0 there (q = |B|²,
     p = B·∇q, w = B·∇p), hence on the whole connected analytic domain.
  2. (§2–3) The circular filament gives an exact example (axisymmetric, zero winding, flux
     function varying on the wall).
  3. (§4–9) **Period theorem.** For the hyperelliptic family of harmonic periods built from the
     null quadric, R(∇Φ) ≢ 0 (Picard–Lefschetz monodromy and determinant certificates).
  4. (§10–16) **Exterior rigidity theorem.** If D ⊂ ℝ³ is a connected open vacuum region
     containing {|x| > R₀}, B ≢ 0, B = O(|x|⁻³), and weak QS holds on one open subset of D, then
     B is rotationally symmetric about a line with K·B = 0; every u is parallel to K; closed
     field lines have identity return map; a regular magnetic axis, and a nonconstant flux
     constant on a toroidal wall, are impossible.
  5. (§17–20) A local version at a filament: a wire satisfying the rank identity in a punctured
     tube is a circle and the total field is locally axisymmetric.
  6. (§21) Scope: compact coils with gaps satisfy the connectivity hypothesis; a perfectly
     enclosing current sheet does not; "approximation is a separate question … no step bounds
     how small a symmetry error can be".

## 3. Checks

| Claim | Check | Result |
| --- | --- | --- |
| §1 rank identity | **proved in Lean** (`WeakQS.rankForm_eq_zero`) for a `C³`, divergence-free field and a `C²` potential, on an open set where the generator does not vanish (the project's `WeakQS` requires that) | **correct** |
| §1 derivation of `[u, B] = 0` | already compiled (`WeakQS.lieBracket_eq_zero`, N-48) | correct |
| §11–12 leading multipoles (falsification) | `scripts/period_rigidity/check_multipole_steps.py` (4-jets, truncated polynomial arithmetic): all twelve degree-2 and degree-3 multipoles at two points; R vanishes exactly for the two axisymmetric ones and is nonzero for all ten others | **as predicted** |
| §13–15 first non-invariant term (falsification) | same script: first-order variation dR/dε around the dipole and the axisymmetric quadrupole for all modes of degree l+1 and l+2 with frequency m ≥ 1 (twelve cases, two points each): nonzero except exactly the translation modes (degree l+1, m = 1), as §14–15 state | **as predicted** |
| §15 exceptional case (n, k) = (5, 3) (falsification) | `scripts/period_rigidity/check_exceptional_mode.py`: leading term P₄/r⁵, degree-5 corrections with m = 1…5 at two points: dR/dε ≠ 0 for m = 2…5, including the exceptional m = 3, and 0 only for the translation m = 1 | **as predicted** |
| §8–9 Gauss–Manin formula (8) and recurrence (9) | re-derived by hand from d(s^{r+1}/y^{2k−1}) and d(s^{r+1}y) | correct |
| §1 "a nonzero vector annihilated by three covectors" | `tripleDet_eq_zero_of_inner_eq_zero`, from the expansion `tripleDet_smul` | correct |
| §11–12 axisymmetry of the leading multipole | `scripts/period_rigidity/check_rank_identity.py` (sympy): R = 0 for the dipole and the axisymmetric quadrupole at two points; R ≠ 0 for (x² − y²)/r⁵ and xz/r⁵ at generic points | consistent |
| §16 "dq ∧ dp ≠ 0 on a dense set" | dipole: \|dq ∧ dp\| ≈ 0.062 at (1, 0, 1) | consistent |
| §16 the wall argument | by reading: the bounded side of the level torus lies in Ω (complement of a solid torus is connected to infinity), the meridian is a field line, Stokes gives zero circulation against ∮\|B\| ds > 0 | correct, given the axisymmetry |
| §10 setup | by reading: B = O(\|x\|⁻³) excludes a monopole; the exterior of a ball is simply connected; rescaling preserves R = 0 (homogeneity) | correct |
| §21 physical scope | by reading: the monopole of the vector potential of a divergence-free compact current vanishes | correct |
| §14–15 only translation modes survive | **proved in Lean** by the pole test (`PoleJet.pole_eq_zero`, on demand), uniformly in the degree `L`, the order `j` and the mode `k`; covers the exceptional `(5, 3)` | **correct** (via a different route) |
| §4–9, §17–20; §13–15 link and assembly | not checked (long symbolic arguments; the source's scripts are not available) | unverified |

No error was found in what was checked.

## 4. What is wrong, or overstated

- **"A stellarator is impossible" does not follow.** The abstract speaks of "an obstruction to
  obtaining a stellarator with rotational transform from localized coils". The theorem is an
  obstruction to **exact weak quasisymmetry** of vacuum fields from localized coils. A
  stellarator in the project's sense (C1–C5) needs neither: C1 is met by vacuum fields with
  certified embedded tori and transform that are not quasisymmetric (Dommaschk QA2R, the
  rational stellarator; their non-QS points are certified by Q-25 (c)); C2 is now the band form
  (finite-time confinement of a stated population). The missing qualifier is "quasisymmetric".
- **The theorem gives no upper bound on confinement times by itself.** It says nothing about
  approximate quasisymmetry (the source says so, §21). An upper bound of any kind needs a
  quantitative version; the rank identity supplies one (below), and it bounds the horizon of
  confinement **certificates built on an approximately conserved quasisymmetric momentum**, not
  the true confinement time. All-time confinement of field lines by KAM tori, which uses no
  symmetry, is untouched (`rationalStellarator_confined_forever_exists`).
- Consistency with earlier project findings: the chart form of C2 was found unsatisfiable on
  open regions containing a resonant surface of a non-integrable field (N-34), and the strong-QS
  jet obstruction (Q-25) excludes strong QS at certified points of both candidates. The source
  extends this in two directions: weak QS (a weaker hypothesis) and a global statement for
  decaying fields.

## 5. What is now proved in Lean

`Theory/Fields/QSRankIdentity` (default build):

- `WeakQS.rankForm_eq_zero`: the rank identity (§1), for `WeakQS B ξ ψ T` on an open set `T`,
  `B` of class `C³` and divergence-free on `T`, `ψ` of class `C²`.
- `not_weakQS_of_rankForm_ne_zero`: **local impossibility**: `R(B)(x₀) ≠ 0` excludes weak
  quasisymmetry on every open set containing `x₀`, for every generator and potential.
- `abs_rankForm_mul_norm_le`, `abs_rankForm_mul_norm_le_max` (**new, quantitative**): for every
  vector field `ξ`, at every point,
  `|R(B)| ‖ξ‖ ≤ max(|ξ q|, |ξ p|, |ξ w|) · G`, with
  `G = ‖∇p‖‖∇w‖ + ‖∇w‖‖∇q‖ + ‖∇q‖‖∇p‖`.
  So where `R(B) ≠ 0`, every unit-size candidate generator has a quasisymmetry defect at least
  `|R(B)|/G`. With `along_xi_p_eq` (`ξ p = B(ξ q) + [ξ, B] q`) the defect of `p` is controlled by
  the derivative of the defect of `q` along `B` and the commutator; similarly for `w`.
- `along_sub_along`: `V(W f) − W(V f) = [V, W] f` for `C²` scalars.

`Sanity/QSRankIdentity` (default build): for the diagonal linear field `(a₀x₀, a₁x₁, a₂x₂)`
(vacuum iff `a₀ + a₁ + a₂ = 0`: `diag_fieldDiv`, `diag_fieldCurl`),
`R = 64 (a₀a₁a₂)² x₀x₁x₂ (a₁ − a₀)(a₂ − a₀)(a₂ − a₁)` (`rankForm_diag`). The axisymmetric
case `(1, 1, −2)` has `R ≡ 0` (`rankForm_axisymmetric`). For `(1, 2, −3)`,
`R(1, 1, 1) = 46080` (`rankForm_witness`), so this vacuum field is weakly quasisymmetric on no
neighbourhood of `(1, 1, 1)` (`not_weakQS_witness`), and every unit vector field has one of the
three defects at least `1/2` there (`witness_defect_ge_half`).

`Theory/Fields/QSAxisObstruction` (default build) formalizes the **second half of the exterior
theorem** (§16), the step from symmetry to impossibility, with the symmetry as hypothesis:

- `generator_parallel`: where `∇q × ∇p ≠ 0`, any two fields annihilating `q` and `p` are parallel;
  so a weak-QS generator is parallel to the rotation generator `K` of a symmetric field.
- `gradient_ne_zero_of_weakQS`: with the project's `WeakQS` (non-vanishing generator), if
  `ξ ∥ K`, `K ≠ 0` and `K × B ≠ 0` (true when `K · B = 0`, `B, K ≠ 0`), then `∇ψ ≠ 0`: the flux
  has no critical point off the axis, so there is no magnetic axis on which `ψ` is extremal.
- `hessian_rank_le_one`: in the note's weaker setting (only `B × ξ = −∇ψ`; the generator may
  vanish), at a critical point with `ξ ∥ K` and `K × B ≠ 0` the Hessian of `ψ` has rank at most
  one, so `ψ` has no Morse–Bott extremum along a closed axis. `Sanity/QSAxisObstruction` meets
  every hypothesis (`B = (−x, −y, 2z)`, `ξ = (ψ₀ − 1)∂_φ`, `ψ = ψ₀²/2 − ψ₀`, `ψ₀ = (x² + y²)z`, at
  `(1, 0, 1)`), so the theorem is not vacuous; there the critical set is the surface `ψ₀ = 1`.

So the exterior theorem now splits into a compiled implication (rotational symmetry with
`K · B = 0` ⇒ no regular axis) and an uncompiled analytic part (decay and weak QS ⇒ that
symmetry, §10–15), whose concrete predictions passed every falsification test above. The
identity return map is not formalized. (Update: the wall argument is now formalized, with
winding-weighted Green on the meridional half-plane in place of Stokes on the meridian disk; see
Corollary [wall] below.)

**Q-40, step 1 (continuation, using TauCeti).** `Theory/Fields/QSContinuation` (default build):
a vacuum field has zero vector Laplacian (`VacuumField.laplacian_eq_zero`), so it is harmonic
(`VacuumField.harmonicOnNhd`) and, by TauCeti's `InnerProductSpace.HarmonicOnNhd.analyticOnNhd`,
real analytic (`VacuumField.analyticOnNhd`); the rank form is then analytic
(`QSRank.analyticOnNhd_rankForm`). By the identity principle:
`VacuumField.rankForm_eq_zero_of_weakQS` (weak QS on one nonempty open subset of a connected
vacuum region forces `R(B) = 0` on the whole region, note §1), and
`VacuumField.lieBracket_eq_zero_of_eventually`, `VacuumField.inner_eq_zero_of_eventually` (a
rotational symmetry `[K, B] = 0`, `K · B = 0` near one point holds on the whole region, note §16).

**Q-40, step 2 (basic potential theory, formalized 2026-12-12).** The expansion at infinity
(§10) needed two standard results absent from Mathlib and TauCeti; both are now compiled
(default build):
- `Theory/Fields/PotentialTheory`: **removable singularity** in ℝ³
  (`Potential.harmonicOnNhd_ball_of_punctured`, and `..._radius` for any radius): harmonic on a
  punctured ball and continuous on the closed ball ⇒ harmonic on the ball. Proof by the Dirichlet
  problem on the ball (TauCeti) and the comparison principle against the barrier `ε(‖y‖⁻¹ − 1)`.
- `Theory/Fields/KelvinTransform`: the **Kelvin transform** `K u y = ‖y‖⁻¹ u(y/‖y‖²)`, with the
  identity `Δ(K u)(y) = ‖y‖⁻⁵ Δu(y/‖y‖²)` (`Potential.laplacian_kelvin`, via a second-derivative
  chain rule and `Δ I = −2‖y‖⁻⁴ y`) and `Potential.harmonicAt_kelvin`.
- `Theory/Fields/ExteriorExpansion`: `Potential.kelvin_kelvin` (involution) and
  **`Potential.exterior_expansion`**: harmonic outside a ball with `|v| ≤ C‖x‖⁻²` ⇒
  `v x = Σ_k p_k(x)/‖x‖^(2k+1)` for large `‖x‖`, `p_k` harmonic homogeneous of degree `k`,
  `p_0 = 0` (note eq. (10)).

**Q-40, step 3 (the rescaling of §10, compiled).** `Theory/Fields/LeadingMultipole` (default
build):
- `QSRank.rankForm_congr` (the rank form depends only on the germ) and
  `QSRank.rankForm_smul_comp_smul`: `R(c B(λ·))(x) = c⁹ λ⁶ R(B)(λx)`;
- `QSRank.PSmooth.rankForm`: for a jointly smooth family `B_s`, `(s, x) ↦ R(B_s)(x)` is smooth;
- `QSRank.hadamard_pow`: **Hadamard's lemma with parameters**. A smooth `f(s, y) = O(|s|^l)` is
  `s^l g(s, y)` with `g` smooth (from Mathlib's `ContDiffOn.parametric_intervalIntegral`);
- `QSRank.rankForm_leading_eq_zero`: if `B x = ‖x‖⁻¹ u(x/‖x‖²)` with `u` analytic and Taylor terms
  vanishing below degree `l`, and `R(B) = 0` near infinity, then the leading multipole
  `B_l x = ‖x‖⁻¹ p_l(x/‖x‖²) = p_l(x)/‖x‖^(2l+1)` has `R(B_l) = 0` near infinity. Proof: the
  rescaled family `B_s(x) = s^-(l+1) B(x/s)` equals `‖x‖⁻¹ ũ(s, x/‖x‖²)` with
  `ũ(s, y) = s^-l u(s y)` smooth up to `s = 0` and `ũ(0, ·) = p_l`; then
  `R(B_s) = s^(−9(l+1)−6) R(B)(x/s) = 0` for `s > 0`, and continuity at `s = 0`;
- `QSRank.exists_leading_multipole`: for `B` harmonic outside a ball, `‖B‖ ≤ C‖x‖⁻²`, not
  eventually zero, and `R(B) = 0` near infinity (which `VacuumField.rankForm_eq_zero_of_weakQS`
  supplies under weak QS), we get `B x = Σ_k ‖x‖⁻¹ p_k(x/‖x‖²)` for large `‖x‖`, a first nonzero
  term `p_l`, and `R(B_l) = 0` near infinity.

**Q-40, step 4 (§10 complete).** `Theory/Fields/LeadingPotential` (default build). The
rescaling limit is generalized to any local, scaling-covariant operator that is continuous along
smooth families (`QSRank.leading_eq_zero_of_covariant`: the rank form, and every continuous linear
function of the derivative). So the leading multipole is also curl and divergence free. By
Euler's identity for the homogeneous field (`QSRank.fderiv_multipole_self`), its potential
`Φ₀ x = −⟪x, p_l(x, …, x)⟫ / (l ‖x‖^(2l+1))` has `∇Φ₀ = B_l` (`QSRank.gradient_leadPot`) and is
harmonic (`QSRank.harmonicAt_leadPot`). **`VacuumField.leading_potential_of_weakQS`**: a vacuum
field on a connected region containing the exterior of a ball, decaying like `‖x‖⁻²`, not
eventually zero, and weakly quasisymmetric on one open subset has such a leading potential, harmonic
near infinity with `R(∇Φ₀) = 0`. This is exactly the input of §11 (`Φ₀ = H S^(−m/2)` with
`Q = −⟪x, p_l⟫/l = S H`).

**Q-40, steps 5–6 (§11–12 complete).** The earlier stop at §11 was wrong. The machinery
listed for it turned out to be modest: a ring identity, Euler relations, divisibility by `S`, and
root multiplicities of one-variable polynomials. Each step avoids the note's local ring of the
cone, fractional powers and logarithmic differentials:
- `Theory/Fields/NullConeAlgebra`, `NullConePoly`, `NullConeBridge`: §11 as polynomial algebra.
  With `G = ∇H·∇H` and the polynomial forms `Q₁, P₁, W₁` of `q, p, w`, there are vectors `u, w`
  such that `u × w = S²(c₀ H¹¹ (x × Θ) + S R)`, where `Θ = L H ∇G − 2(L−1) G ∇H` and
  `c₀ = −32(2L+1)⁴(3L+2)²(4L+1) ≠ 0` (`cross_u_w`, a ring identity checked by `ring` in chunks).
  The Euler reduction `S (u × w) + P₁Q₁ det(a, b, c) x = 0` holds for harmonic homogeneous `H`.
  On the field side, `R(∇(H‖x‖^−(2L+1)))` is a positive multiple of `det(a, b, c)`
  (`rankForm_Bf`), so `R = 0` forces the polynomial vector `Z = c₀H¹¹(x × Θ) + S R` to vanish
  (`eval_Zp_eq_zero`).
- `NullConeLeading`, **`VacuumField.leading_null_cone`**: the leading potential is
  `−l⁻¹ H ‖x‖^−(2L+1)` with `H ≠ 0` harmonic and homogeneous of degree `L = l − 1`, and `Z = 0`.
  §10 needed a fix here: the leading index is now the first `k` whose diagonal `p_k(x, …, x)` is
  nonzero (a nonzero `p_k` can vanish on the diagonal). `cone_cross_eq_zero` gives (13) on the
  cone: `z × Θ(z) = 0` wherever `z·z = 0` and `H(z) ≠ 0`.
- `ConeRestriction`, `eq_zero_of_Nc`: a harmonic homogeneous polynomial vanishing on the
  complex null cone is zero. A polynomial vanishing there is divisible by `S` (division monic in
  `x₀`), and TauCeti's Fischer disjointness does the rest.
- `BinaryForms`: on `N(t) = (t, (1−t²)/2, i(1+t²)/2)`, `P = H∘N` and `g = G∘N` satisfy (14):
  `(2L−1) g = (2L−1) P'² − 2L P P''` (`fourteen`). They also satisfy the logarithmic form of (13),
  `L P g' = 2(L−1) g P'` (`odeW_eq_zero`).
- `LeadingAxis`:
  - every root of `P` has multiplicity `L` or `2L` (`rootMultiplicity_eq`), so `P = κ q^L` with
    `deg q ≤ 2`, and `q = e·N` for some `e ∈ ℂ³`;
  - then `H − κ(e·x)^L = S R`, and the rotation generator `(e × x)·∇` commutes with `Δ`
    (`laplacian_rotGen`) and kills `e·x` and `S`;
  - by Fischer it kills `H`, and the real or the imaginary part of `e` is a nonzero real axis
    (`exists_axis`);
  - this route needs no antipodal root pairing.
- **`VacuumField.leading_axisymmetric`**: a decaying vacuum field that is weakly quasisymmetric
  on an open set has an axisymmetric leading multipole: `(e × x)·∇H = 0` for a real `e ≠ 0`.

**Q-40, steps 7–8 (§13–15: the analytic frame and the core computation).** An earlier stop
here listed spherical harmonics, the rank form to every order, and translations as large
infrastructure. Two of the three turned out to be modest, and the third was avoided:
- `RankLinearization` (step 7a): rotation equivariance of `R` (`QSRank.rankForm_conj`), the
  rank identity at order `j` of the multipole series with remainders (`QSRank.tendsto_order`),
  and the invariance of the linearized identity at the first non-invariant order
  (`QSRank.rankLin_conj_eq`). Step 7b: additivity in the direction (`QSRank.rankLin_add`).
- `LinearizedBridge` (step 7c): for polynomial fields `B = ‖x‖^(−e) V`, the linearized rank
  form is a power of `‖x‖` times the `τ`-linear part of a symbolic determinant
  (`NullCone.rankLin_BV`).
- **The pole test** (step 8) replaces the note's §14 analysis at the pole (associated Legendre
  expansions in `θ`) and its exceptional check `(n, k) = (5, 3)`. Write a homogeneous polynomial
  of degree `D` and azimuthal mode `μ` as `w^μ z^(D−μ) φ(u)`, with `u = w w̄ / z²`. Then `∂_w`,
  `∂_w̄` and `∂_z` act on the one-variable jet `φ` by explicit rules. The linearized rank
  numerator, with the axisymmetric leading harmonic of degree `L` and a perturbation of degree
  `L + j` and mode `k`, has two pole coefficients `c₀, c₁` that are polynomials in `(L, j, k)`.
  In closed form, `c₀ = K₀ L k (L+1)⁸ (L+2)² ∏ᵢ₌₁⁶ (k+i) (2L+2j+2−Lk) B` with
  `B = (2j−1−L(k−1))² + L(L+2)(k−1) − 1`. On the family `Lk = 2L+2j+2`, `32 c₁` is a factored
  polynomial with a positive-coefficient factor. Hence `c₀ = c₁ = 0` forces `(j, k) = (1, 1)`,
  the translation mode (`PoleJet.pole_zero_imp`, default build).
- The closed forms are proved for **all** integer `(L, j, k)`, not sampled: the pipeline is
  written over an abstract operations record, and a parametricity theorem gives both naturality
  (`PoleJet.pole_rel`, `PoleJet.check_rel`) and degree bounds by max-plus evaluation. Checks on
  a grid exceeding those bounds then prove the identities by the combinatorial Nullstellensatz
  (`PoleJet.pole_eq_zero`). This last part is on demand (`PoleJetGrid0A`, `PoleJetGrid0B`,
  `PoleJetGridF`, `PoleJetCore`; about 3.5 GB peak, 11 minutes on the laptop), standard
  axioms. `scripts/period_rigidity/pole_jet.py` derives the closed forms (4 s), and they agree
  with a brute-force Cartesian evaluation.

**Q-40, completed: link (B) and assembly (E).** The exterior theorem is now a Lean theorem.
- (B) `PoleJetLink`: the pole chart `J f(u) = f((1+u)/2, i(u−1)/2, 1)`, its chain rule and the
  jet rules under Euler's and the mode identity, and a semantic relation for the pipeline's dual
  jets, proved operation by operation. The pole coefficients of the pipeline are `−128 i` times
  the first two pole-jet coefficients of the τ-part of the symbolic determinant of
  `rankLin_BV`; with the normalization of harmonic jets this gives `PoleJet.pole_zero_of_snd`,
  and with the pole test only `(j, k) = (1, 1)` survives (`PoleJet.modes_eq_one`, on demand).
  **Lemma [modes] in the form stated** (`Theory/Fields/ModesLemma`, default build;
  unconditional `Modes.modes`, `Modes.modes_int` in `ExteriorRigidityFull`, on demand): for
  complex fields the gradient is taken by partial derivatives (`cgrad`) and the rank form is
  complex bilinear (`crank`: `q = B·B`, `p = B·∇q`, `w = B·∇p`, `R = ∇q·(∇p × ∇w)`). With
  `Φ₀ = r^{−2ℓ−1} Ψ`, `Φ₁ = r^{−2ℓ−2j−1} η` (`Ψ`, `η` complex polynomials allowed), if
  `d/dτ|₀ R(∇(Φ₀ + τ Φ₁)) = 0` on `ℝ³ ∖ {0}` then `j = k = 1` (`modes_of_poleTest`), and
  for any `k ∈ ℤ ∖ {0}`, `j = 1`, `k = ±1` (`modes_int_of_poleTest`, by conjugation). The
  reduction `snd_eq_zero_of_rank`: off the origin `∇(Φ₀ + τΦ₁) = r^{−e}(V₀ + τV₁)`
  (`fieldTau_eq`), `R(r^{−e}V) = r^{−9e−12} detV e V` (`crank_of_eq`), the `τ`-derivative is
  the `τ`-coefficient (`coeff_one_evalX`), and a complex polynomial vanishing on `ℝ³ ∖ {0}` is
  zero (`poly_eq_zero_of_eval`, `MvPolynomial.funext_set` on positive reals).
- (E) `MultipoleOrders`, `PolyModes`, `PoleModesCore`, `ExteriorLink`, `ExteriorInduction`,
  `ExteriorTranslate`, `ExteriorRigidity`:
  - every multipole is `Bf n F` for a harmonic homogeneous `F` (`NullCone.exists_pot`);
  - azimuthal modes by a complex change of variables, not by averaging over rotations
    (`modes_eq_zero`, `lsub_rzC_modeP`); a rotated frame with the axis along `z`
    (`exists_frame`, `conj_Bf`, `rotGen_lsub`);
  - the order-`l+1` correction is a transverse translation (`exists_correction`). Re-expansion
    about the translated origin (`translate_mpole`, `hasDerivAt_Bf`) removes it, and
    `series_data` gives the Kelvin series of the rotated and translated field with the rank
    identity and harmonic potentials at every order;
  - the induction over orders (`eqvZ_all`, `invZ_all`): every multipole is the field of a
    rotation-invariant harmonic. So the field commutes with the rotations far out
    (`lieBracket_of_eqv`) and has no azimuthal component (`inner_K_Bf`);
  - `O(‖x‖⁻³)` decay excludes the dipole (`diag_one_eq_zero_of_decay`), so `L ≥ 1`;
  - continuation over the region (`VacuumField.lieBracket_eq_zero_of_eventually`,
    `VacuumField.inner_eq_zero_of_eventually`).
- **`VacuumField.exterior_rigidity_of_poleTest`** (default build) takes the pole test as a
  hypothesis `PoleTest`. **`VacuumField.exterior_rigidity`** (`ExteriorRigidityFull`, on demand,
  `scripts/check_axioms_heavy.lean`) discharges it with `pole_eq_zero`. Hypotheses:
  - a vacuum field on a preconnected region `D ⊇ {‖x‖ > R}`;
  - `‖B x‖ ≤ C‖x‖⁻³` there, and `B` not eventually zero;
  - weak quasisymmetry on a nonempty open `T ⊆ D` with a `C²` potential.

  Conclusion: `c, a ≠ 0` with `[K, B] = 0` and `K · B = 0` on `D`, for `K y = a × (y − c)`.
  Standard axioms only. No Legendre theory was needed.
- The note's `B ≢ 0` enters as "`B` is nonzero at points arbitrarily far out". By analyticity
  on the connected region the two are equivalent.

**Consequences, compiled (14 December 2026).** Follow-up results requested for the
exterior-rigidity paper in preparation (its §§2.2, 4, 5):
- **No rotational transform** (`Theory/Fields/ExteriorTorus`): if `[K, B] = 0` and `K · B = 0`
  on `D` for a rotation field `K y = a × (y − c)`, `a ≠ 0` (any line, possibly tilted and far
  away), then every field torus about the `z`-axis **with image in `D`** has `ι = 0`
  (`PoleJet.iota_eq_zero_of_rotation`). The proof is the paper's §4: Grönwall makes `K` keep a
  fixed direction along each field line, a curve visiting every azimuth lies in no vertical
  plane, and an extremal line of `S = (a_y K_x − a_x K_y)/K_z` with `ι ≠ 0` forces `K_z` to
  change sign. `IotaOnTorus` has no condition that the torus lies in `D`; the hypothesis is
  explicit. A field torus in `D` makes `B` nonzero arbitrarily far out
  (`PoleJet.ne_far_of_fieldTorus`), so this hypothesis of the exterior theorem is discharged.
  Composed: **`VacuumField.exterior_iota_zero`** (weak QS on an open set) and
  `VacuumField.exterior_iota_zero_of_rank` (`R(B) = 0` on `D`), on demand; default-build
  versions take the pole test as hypothesis (`…_of_poleTest`).
- **Density of the obstruction**: `VacuumField.rank_rigidity` (`R(B) = 0` on a nonempty open
  subset gives the rotation symmetry) and `VacuumField.rank_dense` (a field torus in `D` with
  `ι ≠ 0` makes `{x ∈ D | R(B)(x) ≠ 0}` open and dense in `D`). The leading chain now has rank
  forms (`leading_potential_of_rank`, `leading_null_cone_of_rank`,
  `leading_axisymmetric_of_rank`, `exterior_rigidity_of_rank_of_poleTest`).
- **Strong ⇒ weak** (`Theory/Fields/StrongToWeak`): `StrongQS B u ψ C_s T` (`B × u = ∇ψ`,
  `B · u = C_s(ψ)` with `C_s` a differentiable function, `div u = 0`) on an open `T` where the
  vacuum field `B` is nonzero gives `u · ∇|B|² = 0` and `WeakQS B (−u) ψ T` (`strong_to_weak`).
  This extends `StrongQSAt` (constant `C`) and the divergence formula `fieldDiv_fqsGen` to a
  variable coefficient (`divergence_fqsGenFun_of_hasFDerivAt`).
- **The QA2R field** (`Design/DommaschkQA2RRank`, on demand): `R(B)` is computed from the jets of
  `B` by a small expression language with a soundness theorem for formal differentiation
  (`Theory/Fields/RankJet`: `RankJet.rankForm_eq_rankQ`). At `x_* = (1, 0, 1/32)`, where
  `r₂ = 1` and `log r₂ = 0`, the `120` jets `∂_α B_i(x_*)`, `|α| ≤ 3`, are exact rationals
  (generated table `DommaschkQA2RRankData`, every entry re-checked by kernel evaluation in
  `DommaschkQA2RRankCheck00`–`22`, about 6 GB each, built alone). Results:
  - **`rank_interval`**: `0.194678178521 < R(B)(x_*) < 0.194678178522`;
  - **`no_QA2R_patch`**, **`no_QA2R_strong_patch`**: the QA2R field is weakly quasisymmetric
    (with `C²` potential) on no nonempty open subset of `{x² + y² > 0}`, and strongly
    quasisymmetric on none (the region is connected, `isPreconnected_domain`). This answers
    Q-25 (c) for the Dommaschk target, in the strong form: no open set at all;
  - **`sharp_value`**, **`sharp_interval`**: the least value `μ_*` of
    `max(|u · ∇q|, |u · ∇p|, |u · ∇w|)` on unit vectors at `x_*` is `‖M⁻¹ 𝟙‖⁻¹`
    (`RankJet.isLeast_muOf`: the columns of `M⁻¹` have pairwise non-negative inner products,
    kernel-checked), and `0.012892288699 < μ_* < 0.012892288700`;
  - **`qa2r_separation`**, **`qa2r_separation_small`**: a constant unit `u ⊥ ∇|B|(x_*)`
    (`exists_perp`) with `ψ(x) = −(B(x_*) × u) · x` has all three weak-QS residuals zero at
    `x_*` (`div ξ = 0` everywhere) and at most `δ` on a ball, although `μ(u) ≥ μ_* > 0`. So the
    pointwise obstruction gives no lower bound on the residuals over a region;
  - **`no_QA2R_usual_strong_patch`** (`Design/DommaschkQA2RConstants`, on demand; Cor [noqa]
    for the usual strong condition): the usual strong condition (`UsualStrongQS`,
    `Theory/Fields/UsualStrong`, default build: `B × u = ∇ψ`, `∇ · u = 0` and
    `L_u (B·) = 0`, i.e. `⟪DB(u), v⟫ + ⟪B, Du(v)⟫ = 0`) holds for QA2R on no nonempty open subset
    of `{x² + y² > 0}`. By Cartan's formula `D(B·u) = L_u(B·)` when `curl B = 0`
    (`fderiv_inner_eq_lie_flat`), so `B·u` is locally constant and the usual condition gives
    `StrongQS` on a ball (`UsualStrongQS.strongQS`, `exists_ball_strongQS`) and `WeakQS B (−u) ψ`
    where `B ≠ 0` (`UsualStrongQS.weakQS`); `u(|B|) = 0` is not assumed, it follows;
  - **the constants after Prop [quant]** (`Design/DommaschkQA2RConstants`): at `x_*`,
    `17.31970804 < N = |∇p||∇w| + |∇w||∇q| + |∇q||∇p| < 17.31970805` (`rankWeight_interval`)
    and `0.011240269 < |R(B)|/N < 0.01124027` (`rank_div_weight_interval`), from the exact
    rational gradients and 18-digit rational square-root brackets (kernel-checked).
  The table generator is `scripts/dommaschk_qa/emit_rank_table.py` (untrusted; Lean re-checks).
- **The paper's definition of the QA2R field** (Appendix A; `Theory/Fields/CylTrig`,
  `Design/DommaschkQA2RPaperData`, `Design/DommaschkQA2RPaper`, default build). The 42 records
  of the paper's ancillary file `qa2r_field.txt` (copied to `scripts/dommaschk_qa/`, SHA-256 of
  the candidate matching) are transcribed mechanically by `emit_paper_field.py` into `paperRec`,
  with `V_k = trig_k(m_k φ) Σ c R^p (ln R)^i z^j` read literally (`R = √(x² + y²)`,
  `φ = arg(x + iy)`). Results: `paperA_eq` (the paper's `a_k` are `candidate k`), `Vpaper_eq`
  (`V_k = scale_k · eval (P k)` on `D_*` whenever `a_k ≠ 0`, from the kernel check
  `paperCheck_all` via `CylAlgebra.cylPotential_eq_of_check` and `trigR_eq`:
  `trig(mφ) R^m` = Re/Im `(x + iy)^m`), **`field_eq_paper`** (on `D_*`,
  `field candidate y = toroidal y + Σ_k a_k ∇V_k(y)`), `toroidal_eq`
  (`toroidal = (−y, x, 0)/(x² + y²)`) and `hasGradientAt_cylPhi` (`∇φ = toroidal` off the cut).
  **The printed Appendix A** (`Design/DommaschkQA2RAppendix`, default build) identifies the
  records with the printed definition `V_k = trig_k(m_k φ) F_k`, `F_k = D_{m,l}` or `N_{m,l}`
  given by `F_RR + F_R/R − m² F/R² + F_zz = 0` and Cauchy data `(z^l/l!, 0)` or `(0, z^l/l!)`
  at `R = 1`: `layout_eq` (each record's `cos/sin` and `m` follow the printed layout `layout k`);
  `radial_pde`, `cauchy_value`, `cauchy_deriv` (every record's monomial sum solves the radial
  equation and has the data of its layout type and `l`; kernel check `recordCheck_all` of a
  symbolic operator `opList` with soundness `radialSum_dR`, `radialSum_dz`,
  `radialSum_normalize`); `recurrence_unique` (the paper's construction
  `f_j'' − m² f_j = −e^{2u} f_{j+2}` determines the `f_j` from their data at `u = 0`, by ODE
  uniqueness solved downward; stated for the coefficient families, i.e. in the class
  `F(e^u, z) = Σ_j f_j(u) z^j/j!`); `table1` (the 33 rows of Table 1 transcribed from the
  LaTeX), `paperA_eq_table1` (`paperA k` is the table entry, `0` if absent) and `table1_labels`
  (the printed labels are `layout k`, coefficients nonzero). Examples `F0_eq` (`D_{0,1} = z`),
  `F7_eq` (`N_{2,0} = (R² − R⁻²)/4`).
- **Glue for the paper's §[formal]** (`Theory/Fields/ExteriorLine`, default build; unconditional
  forms in `ExteriorRigidityFull`, on demand). Field tori about an arbitrary line
  (`IotaOnTorusAbout ρ d B`: the field moved by the orientation-preserving rigid motion
  `y ↦ ρ y + d` has a field torus about the `z`-axis); vacuum fields, `R(B)`, exterior containment
  and decay move with the field (`VacuumField.motion`, `rankForm_motion`, `exterior_motion`);
  hence `VacuumField.exterior_iota_zero_about`, `exterior_iota_zero_about_of_rank`,
  `rank_dense_about`. Nontriviality: `VacuumField.exists_far_ne_iff` (nonzero at arbitrarily large
  norm ⇔ `B ≢ 0` on `D`) and `exterior_rigidity_of_exists_ne`.
- **Proposition [parallel]** (`Theory/Fields/QSParallel`, `Theory/Fields/ZonalHarmonic`, default
  build; unconditional form in `ExteriorRigidityFull`). `VacuumField.weakQS_parallel`: under the
  hypotheses of Theorem [rigid], with `K y = a × (y − c)` the rotation field, `ξ × K = 0` on `T`
  and `∇ψ ≠ 0` wherever `B ≠ 0` and `K ≠ 0`. The key step `VacuumField.crossQP_dense`
  (`∇q × ∇p ≠ 0` on an open dense subset of `D`) is proved differently from the paper: the
  leading multipole is, after a rotation, `c ∇(‖x‖^(−(2L+1)) Z_L)` with `Z_L` the zonal
  harmonic (`eq_C_mul_zonal`); for it `B ≠ 0` off the origin (`Z_L` has no singular zeros,
  `exists_pderiv_zonal_ne`), and `∇q × ∇p ≡ 0` with the Euler relations would make
  `p q^(−s)`, `s = (3L+7)/(2L+4)`, constant on `ℝ³ ∖ 0`; its values at the north pole and at the
  south pole (`L` odd) or on the equator (`L` even, `|Z_L(e_x)| < 1`) differ
  (`crossQP_Bf_zonal_ne`).
- **Proposition [regular]** (`Theory/Fields/RegularTorus`, default build).
  `Forms.fieldTorus_of_regular_level`: a `C²` doubly periodic immersed torus
  `K(u, φ) = cylPoint (R u φ) φ (Z u φ)` in `{R > 0}`, inside an open set where `B` is `C¹` and
  divergence-free and `s` is a `C²` first integral with `s ∘ K` constant, `∇s ≠ 0` and `B_φ ≠ 0`
  on the torus, whose sections wind `(1, 0)` about a continuous periodic reference point, is after
  reparametrising `u` a field torus (`IotaOnTorus`) with `ι = −Q/P` (`P ≠ 0`), where `P`, `Q` are
  the periods of `λ = ⟪∇s/|∇s|² × B, ·⟫`. `fieldTorus_of_regular_level_winding` allows winding
  `ε = ±1` in `u` and `h ∈ ℤ` in `φ`, with `ι = h − εQ/P`. The paper's form,
  `fieldTorus_of_regular_level_jordan` (`Theory/Fields/RegularTorusJordan`): each section is a
  simple closed curve and the reference point lies off it in a bounded component of the
  complement; the winding hypothesis is then derived from TauCeti's Jordan index theorem
  (winding number `±1` inside a simple closed curve) and its degree theorem (winding number =
  argument change / `2π`), with a continuous argument on the plane from Mathlib's continuous
  logarithm on simply connected sets.
- **Proposition [currents]** (`Theory/Fields/CurrentMeasure`, default build). A compactly
  supported finite vector measure is `J = j μ` (`μ` finite, `μ Kᶜ = 0` for a compact `K`, `j`
  bounded measurable), with `div J = 0` meaning
  `∫ ⟪∇φ, j⟫ dμ = 0` for smooth compactly supported `φ` (`DivFreeCurrent`). Its Biot–Savart field
  is `C^∞` and a vacuum field on `Kᶜ` (`vacuumField_biotSavartMeasure`; the curl uses a smooth
  cut-off, `integral_fderiv_current_eq_zero`) and satisfies `‖B x‖ ≤ C‖x‖^(−3)` for large `‖x‖`
  (`biotSavartMeasure_decay`, through `∫ dJ = 0`, `integral_current_eq_zero`). Integrable
  densities: `vacuumField_biotSavart_density`. The proof works with `B` directly rather than
  with the vector potential `A`. **The paper's revised proof through `A` (15 Dec):**
  `Theory/Fields/CurrentPotential` (default build) follows it step by step for `J = j μ`. Steps:
  `div A = 0` by the cut-off argument (`divergence_fderiv_vecPot`); `curl B = ∇ div A − ΔA = 0`
  (`fieldCurl_curl_vecPot`, with `D2_symm` and `D2_laplacian` from the kernel);
  `A(x) = −(4π)⁻¹ ∫ ⟪(x − y)/|x − y|³, j⟫ y dμ` (`vecPot_eq_moment`); the `D²G` bound for
  `|x| > 2ρ` (`norm_fderiv_vecPot_le`, `curl_vecPot_decay`). `curl A` is the Biot–Savart field
  (`curl_vecPot_eq_biotSavart`). For a compactly supported `C¹` density with `div J = 0` the
  proposition is `currents_density`. The polar decomposition (`Theory/Fields/CurrentPolar`, default
  build): every vector measure `J` with values in `ℝ³` has finite variation `|J|`
  (`Polar.isFiniteMeasure_variation`) and is `J = j |J|` with `j` measurable and `|j| = 1`
  everywhere (`Polar.exists_polar`, from the Radon–Nikodym derivatives of the components and
  `|j μ| = |j| μ`). If `J` vanishes on subsets of `Kᶜ`, then `|J| Kᶜ = 0`, and
  `biotSavart_vectorMeasure` applies the two results above to every compactly supported `J`.
- **Example [loop]** (`Theory/Fields/CircularLoopQS`, default build). For a circular wire of
  radius `a` in the plane `z = z₀` with current `I`: `curl A = B` off the wire
  (`fieldCurl_loopPotential`); `A`, `B` commute with rotations about the `z`-axis; `B × K = −∇P`
  with `P = ⟪A, K⟫` (`cross_loopField_rotGen`, from `DA·K = e_z × A`); hence `weakQS_loop`: `ξ = K`,
  `ψ = P` solve the weak quasisymmetry equations off the axis, the wire and the zeros of `B`.
  `B = μ₀I/(2a) e_z` at the centre (`loopField_center`), and `P` is the elliptic integral
  `(μ₀IaR/4π) ∫ cos t /√(R² + a² + (z − z₀)² − 2aR cos t) dt` (`loopFlux_cyl`). Near the
  wire (`Theory/Fields/LoopAsymptotics`, default build), with `R = a + ρ cos θ`,
  `z = z₀ + ρ sin θ` and uniformly in `θ`, `φ`: `P = (μ₀Ia/2π) log (a/ρ) + O(1)`
  (`loopFlux_asymptotic`) and `∂P/∂ρ = −μ₀Ia/(2πρ) + O(1 + |log (ρ/a)|)`
  (`loopFlux_deriv_asymptotic`), for `0 < ρ ≤ a/2`. The elliptic curve
  (`Theory/Fields/LoopEllipticCurve`, default build): with `d± = (R ± a)² + (z − z₀)²`,
  `δ = d₋/d₊` and `x = tan²(t/2)`, `P = μ₀IaR/(π√d₊) ∫_{x>0} (1 − x)/(1 + x) dx/√Ψ₂(x)`
  (`loopFlux_eq_curve_integral`). Here `Ψ₂ = 4x(x + 1)(x + δ)` is the 2-torsion polynomial of
  `y² = x(x + 1)(x + δ)` (`loopCurve`), which is nonsingular for `0 < δ < 1`
  (`isElliptic_loopCurve`, `Δ = 16δ²(1 − δ)²`). So `P` is half the integral of `f ω`, with
  `ω = dx/2y` the invariant differential and `f = (1 − x)/(1 + x)`, over the identity component
  of the real points. The paper's quartic in `u = tan(t/2)` is even, and `x = u²` gives this
  cubic model.
- **Remark [ball]** (`Theory/Fields/QSBallEstimate`, default build). `ball_estimate`: if `B` is
  `C^∞`, nonzero and `R(B) ≠ 0` on `U = B_r(x₀)`, there is `C = C(B, x₀, r)` with
  `1 − L r ≤ C δ` for every `C¹` generator `ξ` with `|ξ(x₀)| = 1` and Lipschitz constant `L` on
  `U`, every `C¹` potential `ψ`, and every `δ` bounding `|∇ · ξ|`, `|B × ξ + ∇ψ|`, `|ξ · ∇|B||` on
  `U`; `VacuumField.ball_estimate` for vacuum fields. The proof follows the paper (bump `χ`,
  `α = M^{-t}(χ v)`, `b = α₁ − Lα₂`, `f = α₀ − Lb`, two integrations by parts), with the
  coefficients written as `⟪v, ·⟫` against fixed vector fields so that the constant is visibly
  uniform in `|v| = 1`. Each integration by parts uses only `∇ · ξ = d`, the Lagrange identity
  and `∇ · (∇a × ∇g) = 0` (`along_xi_along_eq`); `∇ · B = 0` is not needed, nor is `L r < 1`.
- **Corollary [wall]** (`Theory/Fields/QSWall`, default build, and `ExteriorRigidityFull`,
  on demand). `VacuumField.not_wall_of_poleTest` (and the unconditional `VacuumField.not_wall`):
  under the hypotheses of the exterior rigidity theorem, if `Ω ⊆ D` is open and bounded with
  `ℝ³ ∖ Ω` connected, no weak quasisymmetry `(ξ, ψ)` on `Ω` (`ξ ∈ C¹`, `ψ ∈ C²`) has a level set
  of `ψ` with a compact connected component free of critical points. The paper's Stokes step
  on a disk is replaced by Green's theorem with winding weights (TauCeti
  `green_ac_winding`) on the meridional half-plane. In order: Prop [parallel] gives the axis
  `c + ℝa`; `ξ ∥ K` forces the level component `S₀` off the axis (`eq_zero_of_cross_axis`) and
  makes it a surface of revolution (`Core.circ_mem`); the meridional field `(B·e₁, B·u)` is
  cut off near the section `Cs` of `S₀` (`Core.exists_cutoff`), is transverse to `ψ ∘ ι`
  there (`Core.transverse`), and leaves `Cs` invariant (`Core.invariant`), so it has a closed
  orbit (`PlanarOrbit.exists_closed_orbit`, compactness and pigeonhole on Picard–Lindelöf
  solutions); its circulation `∫|V|²` is positive, while Green's theorem on the swept region
  (circles about the axis lying in `Ω`) gives `∫ w · curl = 0` because `curl B = 0`. The winding
  number vanishes off the swept region because `proj(ℝ³ ∖ Ω)` and `{Re ≤ 0}` are connected,
  unbounded and miss the orbit. The hypotheses `closure Ω ⊆ D` and `B ≠ 0` on `closure Ω` agreed
  for the statement are not needed (only `Ω ⊆ D`; `B ≠ 0` on the component follows from
  `∇ψ ≠ 0`). The "in particular" clause (Sard) is `Theory/Fields/QSWallSard` (default build):
  `VacuumField.eq_of_wall_boundary_of_poleTest` (and the unconditional
  `VacuumField.eq_of_wall_boundary` in `ExteriorRigidityFull`). If `ψ` is `C³` on `Ω`,
  continuous on `closure Ω` and equal to `c₀` on `frontier Ω`, then `ψ = c₀` on `Ω`. The Sard
  step is TauCeti's Morse–Sard theorem `addHaar_image_criticalPoints_eq_zero`, at the sharp
  regularity `C³` for `ℝ³ → ℝ`; `Wall.exists_regular_compact_level` produces the compact regular
  level component.
- **Remark after Prop [strong]** (`Theory/Fields/StrongNormalize`, default build):
  `StrongQS.exists_normalized`: if `C_s ∈ C¹` and `C_s(ψ x₀) ≠ 0`, then on a ball about `x₀`
  the rescaled `u / C_s(ψ)` with flux `G ∘ ψ`, `G' = 1 / C_s`, is strongly quasisymmetric with
  `B · u = 1`. (`C¹` of `C_s` is assumed; the case `C_s ≡ 0` is not treated.)
- **Converse to Prop [rankzero]** (`Theory/Fields/RankConverse`, default build, and
  `ExteriorRigidityFull`, on demand): `VacuumField.exists_ball_weakQS_of_rank_of_poleTest` (and
  the unconditional `VacuumField.exists_ball_weakQS_of_rank`): if `R(B) = 0` on a nonempty open
  `U`, under the hypotheses of Theorem [rankrig], some ball in `U` carries a `C²` flux `ψ` with
  `WeakQS B K ψ`, `K y = a × (y − c)`. Theorem [rankrig] gives `[K, B] = 0`; the flux comes from
  the Poincaré lemma on the ball (`weakQS_rotation_of_lieBracket`). Instead of analyticity, the
  proof splits on whether `B ≡ 0` on `U`, and the ball is moved off the axis.
- **Example [loop], the small solid torus** (`Theory/Fields/LoopSolidTorus`, default build).
  `inner_loopField_rotGen`: `⟪B, K⟫ = 0` off the wire (the integrand
  `aR(z − z₀) sin(t − φ)/|x − c(t)|³` is odd about `t = φ`). `fieldLine_mem_halfPlane`: for any
  `B` with `⟪B, K⟫ = 0`, a field line off the axis starting in the half-plane `φ = φ₀` stays in
  it (`g/√(g² + h²)` is constant, `g`, `h` the components of `γ` normal and radial to the plane).
  `loopFieldLine`: a field line of the loop stays in its half-plane and on its level of `P`, so
  it does not twist. `wireFlux_deriv_neg`, `wireFlux_strictAntiOn`: for `μ₀I > 0`, `∂P/∂ρ < 0`
  for `0 < ρ ≤ ρ₀`, uniformly in `θ`, `φ` (from `loopFlux_deriv_asymptotic` and
  `x|log x| < 2√x`). `wireFlux_level`: every level `P_* > P₁` meets each ray `θ = const` of each
  half-plane in exactly one point `ρ_*(θ) ∈ (0, ρ₀)`, and `ρ_*` is continuous and `2π`-periodic.
  So the level set in each half-plane is the closed curve `ρ = ρ_*(θ)`. The paper's coordinates
  `(θ, P, φ)` are not built as a chart.

**The upper bound, precisely.** A confinement certificate from an approximately conserved
quasisymmetric momentum (the route of N-43, Q-29, and the gyro-Noether bound) controls the drift
of the momentum by the defect, so its horizon is of the form `Δ/(C δ)` with `δ` the sup of the
defect over the region. By `abs_rankForm_mul_norm_le_max`, at any point of the region with
`R(B) ≠ 0`, `δ ≥ |R(B)| ‖ξ‖ / G`, so every such certificate has horizon at most
`Δ G / (C |R(B)| ‖ξ‖)`. This is an upper bound on **what the quasisymmetry route can certify**,
not on how long particles actually stay. The link from the field-level defect `(ξ q, ξ p, ξ w)`
to the momentum drift is N-43 (Q-29), not yet compiled.

## 6. Techniques

- **Annihilator / triple-product expansion** (`tripleDet_smul`): the exact identity behind both
  the rank identity and its quantitative form. Reusable for any "three first integrals in three
  dimensions" argument.
- **Analytic continuation of a polynomial differential identity** (source §1, §10): formalized
  through TauCeti's real analyticity of harmonic functions (`VacuumField.rankForm_eq_zero_of_weakQS`).
- **Cone restriction instead of local rings** (§11–12): replace "order of vanishing along the
  null cone" by divisibility by `S` and Fischer disjointness, and the conic by the polynomial
  parametrization `N(t)`; root counting is then about one-variable polynomials.

## 7. Verdict

The note's local core is correct and is now a compiled theorem with a quantitative strengthening
the note lacks. Of the global exterior theorem, the step from symmetry to the impossibility of a
regular axis is compiled, and so is the analytic step to symmetry (§10–15, Q-40:
`VacuumField.exterior_rigidity`, with the pole test replacing the Legendre analysis). All 29
falsification tests of its predictions (leading multipoles, first non-invariant terms, the
translation exception) came out exactly as the note states. No mathematical error was found. The headline is overstated: it rules out exactly
quasisymmetric vacuum fields from localized coils, not stellarators. Under the weakened C1–C5 it
removes only the exact-QS route to C2, which the contract no longer requires. Its practical
content, through the quantitative bound, is that approximate quasisymmetry can certify
confinement only up to a horizon inversely proportional to the computable lower bound
`|R(B)|/G` of the defect.

## 8. Changes to the graph

| Source item | Note or registry | Result |
| --- | --- | --- |
| Whole source; C1–C5 assessment | — | this note, N-219 |
| §1 rank identity | — | compiled: `Theory/Fields/QSRankIdentity`, `Sanity/QSRankIdentity` |
| quantitative defect bound | Q-25 row | (d) partly answered for weak QS: pointwise lower bound `|R(B)|/G`; certified `R(B)(x_*)` and sharp `μ_*` for QA2R |
| exterior-rigidity paper, §§2.3, 4, 5 | Q-25 row | compiled: `exterior_iota_zero`, `rank_rigidity`, `rank_dense`, `strong_to_weak`, QA2R `rank_interval`, `no_QA2R_patch`, `no_QA2R_strong_patch`, `sharp_value`, `sharp_interval`, `qa2r_separation`; Q-25 (c) answered for the Dommaschk target |
| §10–16 exterior theorem | — | compiled: `VacuumField.exterior_rigidity` (`ExteriorRigidityFull`, on demand) and `VacuumField.exterior_rigidity_of_poleTest` (default build); §16 in `QSAxisObstruction`; Q-40 answered |
| headline "stellarator impossible" | G-10 row | remark: only exact QS is excluded; no clause of C1–C5 needs it |
