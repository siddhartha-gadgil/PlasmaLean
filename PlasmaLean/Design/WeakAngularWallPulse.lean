/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.WallRotationOrbits
public import PlasmaLean.Design.CharacteristicAperture

/-!
# Finite-time weak transport of an angular wall preparation

N-379 uses exact specular invariance at every regular return to control
the transported distribution in a protected collar. The field is
prescribed and the particles obey collisionless transport.
-/

public section
noncomputable section
namespace PlasmaLean.Design.WeakAngularWallPulse
open MeasureTheory
open scoped RealInnerProductSpace

/-- A sum over smooth flights costs their total time. Reflection does not
add any jump for the tested scalar, even with arbitrarily many returns. -/
theorem flight_sum (value time : ℕ → ℝ) {rate : ℝ}
    (step : ∀ i, |value (i + 1) - value i| ≤ rate * time i) (N : ℕ) :
    |value N - value 0| ≤ rate * ∑ i ∈ Finset.range N, time i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add]
    calc
      |value (N + 1) - value 0| ≤ |value N - value 0| + |value (N + 1) - value N| := by
        simpa [abs_sub_comm, add_comm] using abs_sub_le (value (N + 1)) (value N) (value 0)
      _ ≤ _ := add_le_add ih (step N)

/-- Magnetic or straight flight stays inside the enlarged distance
collar when its travelled length is at most cT. -/
theorem protected_collar {d₀ d₁ length c T w : ℝ} (travel : length ≤ c * T)
    (distance : d₀ ≤ d₁ + length) (protected_ : d₁ ≤ w) : d₀ ≤ w + c * T := by linarith

/-- Normal reflection preserves the two quantities used on the narrow
directional box: absolute normal pitch and signed tangent component. -/
theorem reflection_coordinates {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ω n t : E) (unit : ⟪n, n⟫ = 1) (tangent : ⟪n, t⟫ = 0) :
    |⟪ω - (2 * ⟪ω, n⟫) • n, n⟫| = |⟪ω, n⟫| ∧
    ⟪ω - (2 * ⟪ω, n⟫) • n, t⟫ = ⟪ω, t⟫ := by
  simp only [inner_sub_left, real_inner_smul_left, unit, tangent, mul_one, mul_zero, sub_zero]
  rw [show ⟪ω, n⟫ - 2 * ⟪ω, n⟫ = -⟪ω, n⟫ by ring, abs_neg]
  simp

/-- The retuned fast scalar pressure is at most the total pressure
and the retuned number fraction is bounded by a constant divided by M. -/
theorem retune {p cold fast η M slope : ℝ} (nonneg : 0 ≤ cold) (lo : 0 ≤ η) (hi : η ≤ 1)
    (match_ : p = (1 - η) * cold + η * fast) (growth : slope * M ≤ fast) :
    η * fast ≤ p ∧ η * M * slope ≤ p := by
  have first : η * fast ≤ p := by nlinarith [mul_nonneg (sub_nonneg.mpr hi) nonneg]
  exact ⟨first, by nlinarith [mul_le_mul_of_nonneg_left growth lo]⟩

/-- Increasing the radius and dilating the vessel independently makes
a fixed angular profile uniformly close along the entire gate. -/
theorem choose_scales {A B ε : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (eps : 0 < ε) :
    ∃ D M : ℝ, 0 < D ∧ 0 < M ∧ A / D + B / M < ε := by
  let D := (3 * A + 1) / ε
  let M := (3 * B + 1) / ε
  have d : 0 < D := by dsimp [D]; positivity
  have m : 0 < M := by dsimp [M]; positivity
  refine ⟨D, M, d, m, ?_⟩
  have a : A / D < ε / 3 := by
    apply (div_lt_iff₀ d).mpr
    dsimp [D]
    field_simp
    linarith
  have b : B / M < ε / 3 := by
    apply (div_lt_iff₀ m).mpr
    dsimp [M]
    field_simp
    linarith
  linarith

/-- The neutral 15 keV reference gives exactly the wall pressure. The
lower kinetic-energy stock reaches the protected 80 keV·n₀ target. -/
theorem core_calibration :
    (1e20 + 5e19 + 5e19 : ℝ) * (15 * 1.602176634e-16) = 480652.9902 ∧
    (80 * 5e19 * 1.602176634e-16 : ℝ) < 3 / 2 * 480652.9902 := by norm_num

/-- Global hot/cold interpolation: the cut variation multiplies only
radial laws, and the nonradial error is measured on the product χA. -/
theorem blended_transport {χ₀ χ₁ h c g F₀ F₁ δχ δA : ℝ}
    (hot : 0 ≤ h) (cold : 0 ≤ c) (radial : 0 ≤ g)
    (cut : |χ₁ - χ₀| ≤ δχ) (angular : |F₁ - F₀| ≤ δA) :
    |((1 - χ₁) * h + χ₁ * c + g * F₁) -
      ((1 - χ₀) * h + χ₀ * c + g * F₀)| ≤ δχ * (h + c) + g * δA := by
  have radialDiff : |c - h| ≤ h + c := by
    simpa [abs_of_nonneg hot, abs_of_nonneg cold, add_comm] using abs_sub c h
  calc
    _ = |(χ₁ - χ₀) * (c - h) + g * (F₁ - F₀)| := by congr 1; ring
    _ ≤ |χ₁ - χ₀| * |c - h| + g * |F₁ - F₀| := by
      simpa [abs_mul, abs_of_nonneg radial] using
        abs_add_le ((χ₁ - χ₀) * (c - h)) (g * (F₁ - F₀))
    _ ≤ _ := add_le_add (mul_le_mul cut radialDiff (abs_nonneg _) ((abs_nonneg _).trans cut))
      (mul_le_mul_of_nonneg_left angular radial)

/-- Absolute angular error integrated against a nonnegative diagnostic
weight. Its integral includes the appropriate physical radial density. -/
theorem transport_moment {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (g f w : X → ℝ) {ε : ℝ} (pos : ∀ᵐ x ∂μ, 0 ≤ w x) (hw : Integrable w μ)
    (hf : Integrable (fun x => f x * w x) μ) (hg : Integrable (fun x => g x * w x) μ)
    (error : ∀ᵐ x ∂μ, |g x - f x| ≤ ε) :
    |(∫ x, g x * w x ∂μ) - ∫ x, f x * w x ∂μ| ≤ ε * ∫ x, w x ∂μ := by
  rw [← integral_const_mul]
  apply CharacteristicAperture.moment_error _ _ _ _ hf hg (hw.const_mul ε)
  filter_upwards [pos, error] with x hx bound
  rw [← sub_mul, abs_mul, abs_of_nonneg hx]
  exact mul_le_mul_of_nonneg_right bound hx

/-- Exact repaired-lobe variance has the simple uniform upper bound 2/L. -/
theorem angular_variance {L : ℝ} (large : 1 ≤ L) :
    1 / ((2 * L + 1) * (2 * L + 3)) +
      4 * L / ((2 * L + 1) * (2 * L + 5)) ≤ 2 / L := by
  have p : 0 < L := by linarith
  have a : 1 / ((2 * L + 1) * (2 * L + 3)) ≤ 1 / L := by
    apply (div_le_div_iff₀ (by positivity) p).mpr
    nlinarith [sq_nonneg L]
  have b : 4 * L / ((2 * L + 1) * (2 * L + 5)) ≤ 1 / L := by
    apply (div_le_div_iff₀ (by positivity) p).mpr
    nlinarith
  calc
    _ ≤ 1 / L + 1 / L := add_le_add a b
    _ = _ := by ring

/-- Derivatives of the analytic axis mixture have polynomial cost even at
axis zeros. Here the absolute-value estimates for the weights and the
directors have already been summed. -/
theorem angular_lipschitz_trial {L C : ℝ} (order : 1 ≤ L)
    (bound : C ≤ 16 * 1.415 * (L + 1) ^ 2 + 44 * 1.415 * L ^ 2) :
    C ≤ 160 * L ^ 2 := by
  have h : (L + 1) ^ 2 ≤ (2 * L) ^ 2 :=
    (sq_le_sq₀ (by linarith) (by linarith)).mpr (by linarith)
  nlinarith [sq_nonneg L]

/-- The entire high-energy shell remains beyond any fixed momentum
cutoff once M exceeds the cutoff. Its surviving trace pressure has a
uniform positive floor even while its number tends to zero. -/
theorem escaping_pressure {cold η δ fast actual : ℝ} (ball : 0 ≤ cold)
    (small : cold ≤ 1) (fraction : 0 ≤ η) (error : δ ≤ 1e-6)
    (match_ : 480652.9902 = (1 - η) * cold + fast)
    (transport : fast - 480652.9902 * δ ≤ actual) :
    480000 < actual := by nlinarith [mul_nonneg fraction ball]

/-- An explicit finite degree and a uniform angular error already put
the *total* gross charged power below 597 W/m². -/
theorem finite_power_trial {L ε Q cold : ℝ} (degree : 1e30 ≤ L) (accuracy : ε ≤ 1e-15)
    (ball : cold ≤ 596)
    (power : Q ≤ cold + 3 * 299792458 * 480652.9902 * (Real.sqrt (2 / L) + ε / 4)) :
    Q < 597 := by
  have p : 0 < L := by linarith
  have v : 2 / L ≤ (1.42e-15 : ℝ) ^ 2 := (div_le_iff₀ p).mpr (by linarith)
  have h := Real.sqrt_le_sqrt v
  rw [Real.sqrt_sq (by norm_num)] at h
  linarith

/-- Positive density margins convert uniform pressure and number errors
to the requested pressure-per-particle thermometer inequality. -/
theorem thermometer {p n p₀ n₀ εp εn cap : ℝ} (dn : n₀ - εn ≤ n)
    (dp : p ≤ p₀ + εp) (hc : 0 ≤ cap)
    (margin : p₀ + εp < cap * (n₀ - εn)) : p < cap * n :=
  dp.trans_lt (margin.trans_le (mul_le_mul_of_nonneg_left dn hc))

/-- Prescribed H is curl free. This estimates the genuine scalar weak
force residual without taking a pointwise pressure gradient. -/
theorem weak_force_budget {pressureTest magneticTest pε jε H dξ ξ : ℝ}
    (pressure : |pressureTest| ≤ pε * dξ) (current : |magneticTest| ≤ jε * H * ξ) :
    |pressureTest - magneticTest| ≤ pε * dξ + jε * H * ξ :=
  (abs_sub _ _).trans (add_le_add pressure current)

/-- With t = n×a, the t-component of ω×B uses only the normal pitch and
the small normal field. The sign choice of the oriented frame is immaterial. -/
theorem transverse_lorentz {u Ba w Bn U B N : ℝ} (pitch : |u| ≤ U)
    (field : |Ba| ≤ B) (wa : |w| ≤ 1) (normal : |Bn| ≤ N) :
    |u * Ba - w * Bn| ≤ U * B + N := by
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul]
  have first := mul_le_mul pitch field (abs_nonneg _) ((abs_nonneg _).trans pitch)
  have second := mul_le_mul wa normal (abs_nonneg _) zero_le_one
  simpa using add_le_add first second

/-- If d=k^(-2), δ=k^(-12/5), then d²≤δ≤d. A first normal error O(d)
and a magnetic t-drift proportional to d times that error give O(δ)
in the narrower t-coordinate. Constants do not depend on k. -/
theorem directional_widths {d δ u z A G : ℝ} (hd : 0 ≤ d)
    (cone : δ ≤ d) (narrow : d ^ 2 ≤ δ) (field : 0 ≤ A) (geometry : 0 ≤ G)
    (normal : u ≤ δ + A * d + G * d ^ 2)
    (transverse : z ≤ δ + G * d ^ 2 + A * d * (u + G * d ^ 2)) :
    u ≤ (1 + A + G) * d ∧ z ≤ (1 + G + A * (1 + A + 2 * G)) * δ := by
  have d₂ : d ^ 2 ≤ d := narrow.trans cone
  have gg := mul_le_mul_of_nonneg_left d₂ geometry
  have U : u ≤ (1 + A + G) * d := by linarith
  have joint : u + G * d ^ 2 ≤ (1 + A + 2 * G) * d := by linarith
  have T := mul_le_mul_of_nonneg_left joint (mul_nonneg field hd)
  have cost := mul_le_mul_of_nonneg_left narrow
    (show 0 ≤ G + A * (1 + A + 2 * G) by positivity)
  exact ⟨U, by nlinarith only [transverse, T, cost]⟩

/-- Upper Jacobian of either branch of the sphere in the two measured
coordinates. The rectangle lies away from the equator in the lobe-axis chart. -/
theorem sphere_chart {u z : ℝ} (hn : |u| ≤ 1 / 2) (ht : |z| ≤ 1 / 2) :
    1 / Real.sqrt (1 - u ^ 2 - z ^ 2) ≤ 2 := by
  have U : u ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := (sq_le_sq).mpr (by simpa using hn)
  have Z : z ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := (sq_le_sq).mpr (by simpa using ht)
  have h := Real.sqrt_le_sqrt (show (1 / 2 : ℝ) ^ 2 ≤ 1 - u ^ 2 - z ^ 2 by linarith)
  rw [Real.sqrt_sq (by norm_num)] at h
  apply (div_le_iff₀ (by linarith)).mpr
  linarith

/-- For x=k^(1/5), the peak x²⁵ times the flux-weighted area of a box
with widths U/x¹⁰ and Z/x¹² is proportional to x^-7 = k^(-7/5). -/
theorem box_rate {x U Z : ℝ} (hx : x ≠ 0) :
    x ^ 25 * ((U / x ^ 10) ^ 2 * (Z / x ^ 12)) = U ^ 2 * Z / x ^ 7 := by
  field_simp

end PlasmaLean.Design.WeakAngularWallPulse
