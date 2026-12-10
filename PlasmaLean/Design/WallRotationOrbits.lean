/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.BiotSavart
public import PlasmaLean.Design.GaussGrazingHarmonics
public import PlasmaLean.Design.GyrotropicWallCompatibility
public import PlasmaLean.Design.AngularWallBudget
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # Specular angular laws drawn from rotated templates

The surface argument in N-369 uses absolute continuity of the wall-normal
distribution. These lemmas connect the reflection symmetry of a kinetic
measure to the stress tensor, countable sets of material axes, and the
finite-pulse wall readout. They apply to distributions with atoms as well.
-/

public section
noncomputable section

namespace PlasmaLean.Design.WallRotationOrbits

open MeasureTheory Set Filter

/-- A mixed tangential-normal angular moment is zero for any law preserved
by specular reflection. Integrability is needed when interpreting it as stress. -/
theorem mixed_moment_zero {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (R : X ≃ᵐ X) (preserve : MeasurePreserving R μ μ)
    (normal tangent : X → ℝ) (flip : ∀ x, normal (R x) = -normal x)
    (fix : ∀ x, tangent (R x) = tangent x) :
    (∫ x, normal x * tangent x ∂μ) = 0 := by
  have same := preserve.integral_comp' (fun x => normal x * tangent x)
  change (∫ x, normal (R x) * tangent (R x) ∂μ) = _ at same
  simp_rw [flip, fix, neg_mul] at same
  rw [integral_neg] at same
  linarith

/-- For a self-adjoint stress map, the material normal is either parallel
or orthogonal to every simple principal direction. "Simple" is stated
as the full eigenspace lying on the line through the given vector. -/
theorem simple_direction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : E →ₗ[ℝ] E) (a n : E) (axisValue normalValue : ℝ)
    (symmetric : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y))
    (axis : P a = axisValue • a) (normal : P n = normalValue • n)
    (simple : ∀ v, P v = axisValue • v → ∃ c : ℝ, v = c • a) :
    inner ℝ a n = 0 ∨ ∃ c : ℝ, n = c • a := by
  by_cases eq : normalValue = axisValue
  · exact Or.inr (simple n (eq ▸ normal))
  have h := symmetric a n
  rw [axis, normal, real_inner_smul_left, real_inner_smul_right] at h
  have product : (axisValue - normalValue) * inner ℝ a n = 0 := by linarith
  exact Or.inl ((mul_eq_zero.mp product).resolve_left (sub_ne_zero.mpr (Ne.symm eq)))

/-- Countably many individual null exceptional orientations stay null
even if the selected axis varies measurably or discontinuously. -/
theorem countable_exception {X I : Type*} [MeasurableSpace X] [Countable I]
    (μ : Measure X) (exception : I → X → Prop) (good : X → Prop)
    (null : ∀ i, ∀ᵐ x ∂μ, ¬ exception i x)
    (select : ∀ᵐ x ∂μ, ¬ good x → ∃ i, exception i x) :
    ∀ᵐ x ∂μ, good x := by
  filter_upwards [ae_all_iff.mpr null, select] with x avoid pick
  by_contra h
  obtain ⟨i, occurs⟩ := pick h
  exact avoid i occurs

/-- At an isotropic-stress point the scalar and normal inputs of the
physical moment bound coincide, even if higher angular moments vary. -/
theorem isotropic_stress_incidence (w : HarmonicPulseWallExclusion.WallMoments)
    (readout : w.scalar = w.normal) (pressure : 429000 ≤ w.scalar) :
    104000000 < w.gross :=
  GyrotropicWallCompatibility.isotropic_operating_readout w readout pressure

/-- An isotropic-stress subset occupying six parts per million of the
material already contradicts its whole-gate mean incident-power limit. -/
theorem isotropic_area_limit {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (A : Set X) (hm : MeasurableSet A) (Q : X → ℝ)
    (hi : Integrable Q μ) (hQ : 0 ≤ᵐ[μ] Q)
    (hot : ∀ᵐ x ∂μ, x ∈ A → 104000000 ≤ Q x) (cap : (∫ x, Q x ∂μ) ≤ 600) :
    μ.real A < 0.00000577 := by
  have point : A.indicator (fun _ => (104000000 : ℝ)) ≤ᵐ[μ] Q := by
    filter_upwards [hot, hQ] with x high pos
    by_cases hx : x ∈ A
    · simpa [hx] using high hx
    · simpa [hx] using pos
  have cmp := integral_mono_ae ((integrable_const _).indicator hm) hi point
  rw [integral_indicator_const _ hm, smul_eq_mul] at cmp
  linarith

/-- Averaging the two equal transverse principal stresses of an axial
law tangent to the wall leaves only twice the normal stress off its axis. -/
theorem off_axis_trace {p normal axial : ℝ} (hp : 0 < p)
    (trace : axial + 2 * normal = 3 * p) (cap : normal < 0.000323 * p) :
    0.9997846 * (3 * p) < axial := by linarith

/-- A tangent-axis orbit has azimuthal cosine factor at least 2/π in
the fractional angular moment. This turns the cap into a bound on the
pressure-weighted fraction far from its own axis. -/
theorem axial_cone {J fraction : ℝ} (cap : J < 0.00010732)
    (cost : (2 / Real.pi) * (1 / 4 : ℝ) * fraction ≤ J) :
    fraction < 0.000675 := by
  have hπ := Real.pi_lt_d4
  have hπ0 := Real.pi_pos
  have lower : 0.636 < 2 / Real.pi := (lt_div_iff₀ hπ0).mpr (by linarith)
  by_contra! h
  have positive : 0 ≤ fraction := by linarith
  nlinarith [mul_le_mul_of_nonneg_right lower.le positive]

/-- Polynomial in the momentum direction giving the unrepaired two-axis
density relative to uniform spherical probability. The physical inputs are
orthonormal laboratory axes, a unit normal and a unit momentum direction. -/
@[expose] def twoAxisDensity (L : ℕ) (e₁ e₂ n ω : Fields.Space) : ℝ :=
  let w₁ := Fields.cross e₁ n
  let w₂ := Fields.cross e₂ n
  (2 * L + 1 : ℝ) * (inner ℝ ω w₁ ^ (2 * L) + inner ℝ ω w₂ ^ (2 * L)) /
    ((‖w₁‖ ^ 2) ^ L + (‖w₂‖ ^ 2) ^ L)

/-- The numerator of one corrected lobe after multiplication by its
weight. It can be evaluated even if the reference axis equals the normal. -/
@[expose] def repairedTerm (L : ℕ) (w ω : Fields.Space) : ℝ :=
  let s := ‖w‖ ^ 2
  let y := inner ℝ ω w
  y ^ (2 * L) * (s + L * (2 * L + 3 : ℝ) * (s - y ^ 2))

/-- The analytic two-axis density with zero first normal scalar force at
the material, using the same physical vector inputs as the original law. -/
@[expose] def repairedTwoAxisDensity (L : ℕ) (e₁ e₂ n ω : Fields.Space) : ℝ :=
  let w₁ := Fields.cross e₁ n
  let w₂ := Fields.cross e₂ n
  (repairedTerm L w₁ ω + repairedTerm L w₂ ω) /
    ((‖w₁‖ ^ 2) ^ (L + 1) + (‖w₂‖ ^ 2) ^ (L + 1))

/-- Both lobe numerators are nonnegative for a physical unit direction. -/
theorem repairedTerm_nonneg (L : ℕ) (w ω : Fields.Space) (unit : ‖ω‖ = 1) :
    0 ≤ repairedTerm L w ω := by
  have absBound := abs_real_inner_le_norm ω w
  rw [unit, one_mul] at absBound
  have sqBound := pow_le_pow_left₀ (abs_nonneg (inner ℝ ω w)) absBound 2
  rw [sq_abs] at sqBound
  dsimp [repairedTerm]
  apply mul_nonneg
  · rw [pow_mul]
    positivity
  exact add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (sub_nonneg.mpr sqBound))

theorem repairedTwoAxisDensity_nonneg (L : ℕ) (e₁ e₂ n ω : Fields.Space) (unit : ‖ω‖ = 1) :
    0 ≤ repairedTwoAxisDensity L e₁ e₂ n ω := by
  dsimp [repairedTwoAxisDensity]
  exact div_nonneg (add_nonneg (repairedTerm_nonneg L _ _ unit)
    (repairedTerm_nonneg L _ _ unit)) (by positivity)

/-- Two orthogonal reference axes cannot both be parallel to a unit normal.
The squared cross products are 1−x² and 1−y². -/
theorem two_axes_cover {x y z : ℝ} (unit : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    1 / 2 ≤ 1 - x ^ 2 ∨ 1 / 2 ≤ 1 - y ^ 2 := by
  by_contra! h
  nlinarith [sq_nonneg z]

/-- Normalization of the even power law about its tangent director.
Folded projection of spherical probability onto that director is uniform. -/
theorem lobe_integral (k : ℕ) :
    (∫ u in (0 : ℝ)..1, u ^ k) = 1 / ((k : ℝ) + 1) := by
  rw [integral_pow]
  simp

/-- The mean squared normal projection of a power lobe about a tangent
director, after averaging the transverse azimuth. -/
theorem lobe_normal_moment (k : ℕ) :
    ((k : ℝ) + 1) / 2 *
        ((∫ u in (0 : ℝ)..1, u ^ k) - ∫ u in (0 : ℝ)..1, u ^ (k + 2)) =
      1 / ((k : ℝ) + 3) := by
  rw [lobe_integral, lobe_integral]
  push_cast
  field_simp
  ring

/-- The relative occupation bound for momentum scale k² and angular
exponent 2k⁵ vanishes like 1/k after normalization. -/
theorem lobe_occupation_scale {k : ℝ} (large : 1 ≤ k) :
    (2 * k ^ 5 + 1) / k ^ 6 ≤ 3 / k := by
  have pos : 0 < k := by linarith
  apply (div_le_div_iff₀ (pow_pos pos 6) pos).mpr
  have fifth := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) large 5
  norm_num at fifth
  nlinarith [mul_nonneg (sub_nonneg.mpr fifth) pos.le]

/-- Squared radial momentum times the normalized normal moment also
vanishes, controlling incident power for the same full-number shell. -/
theorem lobe_incidence_scale {k : ℝ} (pos : 0 < k) :
    (k ^ 2) ^ 2 / (2 * k ^ 5 + 3) ≤ 1 / (2 * k) := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

/-- Collisionless transport at grazing creates an odd trace derivative
from a nonzero geodesic derivative of the prepared even distribution. -/
theorem odd_time_derivative {speed rate forward backward source : ℝ}
    (positive : 0 < speed) (observed : rate ≠ 0)
    (atForward : forward + speed * rate = source)
    (atBackward : backward - speed * rate = source) :
    forward ≠ backward := by
  intro same
  have zero : speed * rate = 0 := by linarith
  exact observed ((mul_eq_zero.mp zero).resolve_left positive.ne')

/-- The two leading angular coefficients cancel when their unit phases
have ratio whose (2L)-th power is minus one. -/
theorem cancel_top_phases (z u : ℂ) (d : ℕ) (opposite : u ^ d = -1) :
    z ^ d + (z * u) ^ d = 0 := by rw [mul_pow, opposite]; ring

/-- Squared components of the material normal giving the chosen
inter-lobe angle with cosine −c. -/
theorem equal_lobe_normal {c : ℝ} (low : 0 ≤ c) (high : c < 1) :
    let a := c / (1 + c)
    0 ≤ a ∧ a < 1 / 2 ∧ -a / (1 - a) = -c := by
  dsimp
  have pos : 0 < 1 + c := by linarith
  have half : c / (1 + c) < 1 / 2 := (div_lt_iff₀ pos).mpr (by linarith)
  refine ⟨div_nonneg low pos.le, half, ?_⟩
  field_simp
  ring

/-- A raising operator whose range misses the next kernel propagates
a nonzero leading harmonic through every subsequent time derivative. -/
theorem raising_never_stops {E : Type*} [Zero E] (R : ℕ → E → E) (a : ℕ → E)
    (step : ∀ k, a (k + 1) = R k (a k)) (first : a 1 ≠ 0)
    (noKernel : ∀ k v, R (k + 1) (R k v) = 0 → R k v = 0) :
    ∀ k, a (k + 1) ≠ 0 := by
  intro k
  induction k with
  | zero => exact first
  | succ k ih =>
    intro vanish
    rw [step (k + 1), step k] at vanish
    exact ih ((step k).trans (noKernel k (a k) vanish))

/-- A time set on which the tail vanishes cannot accumulate in the
interval while an analytic coefficient is nonzero anywhere on it. -/
theorem isolated_tail_times {I E : Set ℝ} {f : ℝ → ℂ} {t : ℝ}
    (analytic : AnalyticOnNhd ℝ f I) (connected : IsPreconnected I) (inside : t ∈ I)
    (witness : ∃ s ∈ I, f s ≠ 0) (vanish : ∀ s ∈ E, f s = 0) :
    ¬ (∃ᶠ s in nhdsWithin t {t}ᶜ, s ∈ E) := by
  intro accumulation
  have zeros := accumulation.mono fun s hs => vanish s hs
  have allZero := analytic.eqOn_zero_of_preconnected_of_frequently_eq_zero connected inside zeros
  obtain ⟨s, hs, h⟩ := witness
  exact h (allZero hs)

/-- Integration by parts gives the angular coefficient multiplying the
normal curvature for an even tangent-axis profile on the folded shell. -/
theorem zonal_endpoint_cost (F dF : ℝ → ℝ) (hf : ∀ x, HasDerivAt F (dF x) x)
    (hi : IntervalIntegrable dF volume 0 1) :
    (∫ x in (0 : ℝ)..1, x * dF x) = F 1 - ∫ x in (0 : ℝ)..1, F x := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := id) (u' := fun _ : ℝ => (1 : ℝ)) (v := F) (v' := dF)
    continuous_id.continuousOn
    (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt).continuousOn
    (fun x _ => hasDerivAt_id x) (fun x _ => hf x) intervalIntegrable_const hi
  simpa using h

/-- In laboratory spatial coordinates the curvature contribution is the
only normal moment left by symmetric grazing cuts in the even launch. -/
theorem even_cut_pair (time intrinsic magnetic bend : ℝ) :
    ((time + intrinsic + magnetic + bend) + (-time - intrinsic - magnetic + bend)) / 2 =
      bend := by ring

/-- At a supporting sphere both active tangent directors see outward
curvature at least the inverse radius. This excludes zero normal force
for the original two-lobe loading even at its actual physical size. -/
theorem force_at_support {R k₁ k₂ p L b slope : ℝ}
    (first : 1 ≤ R * k₁) (second : 1 ≤ R * k₂) (b₀ : 0 ≤ b) (b₁ : b ≤ 1)
    (pressure : 480652 < p) (degree : 0 < L)
    (measured : slope = 2 * L * p * (b * k₁ + (1 - b) * k₂)) :
    961304 * L < R * slope := by
  have weights : 1 ≤ R * (b * k₁ + (1 - b) * k₂) := by
    nlinarith [mul_nonneg b₀ (sub_nonneg.mpr first),
      mul_nonneg (sub_nonneg.mpr b₁) (sub_nonneg.mpr second)]
  have positive : 0 < 2 * L * p := by positivity
  have product := mul_le_mul_of_nonneg_left weights positive.le
  rw [measured]
  nlinarith [mul_pos degree (sub_pos.mpr pressure)]

/-- Mean one of the adjusted lobe follows from two elementary folded
angular moments. The ordinate at each endpoint equals one as well. -/
theorem repaired_lobe_mean (L : ℕ) :
    1 / ((2 * L : ℝ) + 1) + L * (2 * L + 3 : ℝ) *
        (1 / ((2 * L : ℝ) + 1) - 1 / ((2 * L : ℝ) + 3)) = 1 := by
  field_simp
  ring

/-- The first two transverse moments retain a small exact variance
after the endpoint adjustment. -/
theorem repaired_lobe_variance (L : ℕ) :
    (1 / ((2 * L : ℝ) + 1) - 1 / ((2 * L : ℝ) + 3) +
     L * (2 * L + 3 : ℝ) * (1 / ((2 * L : ℝ) + 1) -
       2 / ((2 * L : ℝ) + 3) + 1 / ((2 * L : ℝ) + 5))) / 2 =
    1 / ((2 * L + 1 : ℝ) * (2 * L + 3 : ℝ)) +
      4 * L / ((2 * L + 1 : ℝ) * (2 * L + 5 : ℝ)) := by
  field_simp
  ring

/-- The pointwise species pairing cancels the electric term in the
scalar kinetic gradient after the speed factor cancels. -/
theorem paired_electric_weight (q probe : ℝ) :
    q * (probe / 2) + q * (probe / 2) + (-q) * probe = 0 := by ring

end PlasmaLean.Design.WallRotationOrbits
