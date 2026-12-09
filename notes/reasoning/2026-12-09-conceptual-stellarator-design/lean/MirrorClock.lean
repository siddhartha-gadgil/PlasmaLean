module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic

/-!
# Finite-time mirror well and angle estimates

The variable of the well-floor estimate is physical time in the chosen units.
The angular estimate uses the rescaled time of the two-observable oscillator.
The trajectory derivative bounds, energy identity and identification of a lifted
angle with the parallel-velocity observable are inputs from the guiding-centre model.
-/

public section

namespace MirrorClock

open Set

/-- A one-sided derivative estimate controls the actual increment at every time in a
closed interval, including the initial endpoint. -/
theorem floor_growth {f : ℝ → ℝ} {T rate : ℝ}
    (hc : ContinuousOn f (Icc 0 T)) (hd : DifferentiableOn ℝ f (Ioo 0 T))
    (hrate : ∀ s ∈ Ioo 0 T, deriv f s ≤ rate) {t : ℝ} (ht : t ∈ Icc 0 T) :
    f t - f 0 ≤ rate * t := by
  rcases eq_or_lt_of_le ht.1 with heq | hpos
  · simp [← heq]
  have hclosed : Icc 0 t ⊆ Icc 0 T := fun _ hx => ⟨hx.1, hx.2.trans ht.2⟩
  have hopen : Ioo 0 t ⊆ Ioo 0 T := fun _ hx => ⟨hx.1, hx.2.trans_le ht.2⟩
  obtain ⟨s, hs, hmean⟩ := exists_deriv_eq_slope f hpos (hc.mono hclosed) (hd.mono hopen)
  rw [sub_zero] at hmean
  exact (div_le_iff₀ hpos).mp (hmean ▸ hrate s (hopen hs))

/-- Under the slow-drift condition, at least half of the initial certified
energy clearance persists throughout the specified time interval. Here the horizon
is `horizon / ε`, so `horizon` can be chosen as a constant times a bounce count. -/
theorem well_clearance {f : ℝ → ℝ} {h ε c D δ horizon : ℝ}
    (hε : 0 < ε) (hc : 0 < c) (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hcont : ContinuousOn f (Icc 0 (horizon / ε)))
    (hdiff : DifferentiableOn ℝ f (Ioo 0 (horizon / ε)))
    (hdrift : ∀ s ∈ Ioo 0 (horizon / ε), deriv f s ≤ D * δ * ε ^ 6)
    (hbirth : c * ε ^ 4 ≤ h - f 0) (hslow : 2 * D * δ * horizon * ε ≤ c)
    {t : ℝ} (ht : t ∈ Icc 0 (horizon / ε)) :
    c * ε ^ 4 / 2 ≤ h - f t ∧ 0 < h - f t := by
  have hgrowth := floor_growth hcont hdiff hdrift ht
  have htime : t * ε ≤ horizon := (le_div_iff₀ hε).mp ht.2
  have hrate : 0 ≤ D * δ * ε ^ 5 := by positivity
  have hloss : D * δ * ε ^ 6 * t ≤ c * ε ^ 4 / 2 := by
    calc
      D * δ * ε ^ 6 * t = (t * ε) * (D * δ * ε ^ 5) := by ring
      _ ≤ horizon * (D * δ * ε ^ 5) := mul_le_mul_of_nonneg_right htime hrate
      _ = (2 * D * δ * horizon * ε) * (ε ^ 4 / 2) := by ring
      _ ≤ c * (ε ^ 4 / 2) := mul_le_mul_of_nonneg_right hslow (by positivity)
      _ = c * ε ^ 4 / 2 := by ring
  have hgap : c * ε ^ 4 / 2 ≤ h - f t := by linarith
  exact ⟨hgap, lt_of_lt_of_le (by positivity) hgap⟩

/-- If the observable pair has radius at least `r` and the forcing is small,
its signed angular velocity has a uniform positive lower bound. The numerator
is the determinant of the observable pair and its time derivative. -/
theorem oscillator_angular_speed {V Y a μ R m r : ℝ}
    (hm : 0 < m) (hr : 0 < r) (ha : m ≤ a) (hμ : m ≤ μ)
    (hradius : r ^ 2 ≤ V ^ 2 + Y ^ 2) (hforce : |R| ≤ m * r / 2) :
    m / 2 ≤ (V * (a * V + R) - Y * (-μ * Y)) / (V ^ 2 + Y ^ 2) := by
  have hden : 0 < V ^ 2 + Y ^ 2 := lt_of_lt_of_le (by positivity) hradius
  have hrV : |V| * r ≤ V ^ 2 + Y ^ 2 := by
    nlinarith [sq_nonneg (|V| - r), sq_abs V, sq_nonneg Y]
  have herr : |V * R| ≤ m / 2 * (V ^ 2 + Y ^ 2) := by
    calc
      |V * R| = |V| * |R| := abs_mul _ _
      _ ≤ |V| * (m * r / 2) := mul_le_mul_of_nonneg_left hforce (abs_nonneg V)
      _ = m / 2 * (|V| * r) := by ring
      _ ≤ m / 2 * (V ^ 2 + Y ^ 2) := mul_le_mul_of_nonneg_left hrV (by positivity)
  apply (le_div_iff₀ hden).mpr
  nlinarith [neg_le_abs (V * R), mul_le_mul_of_nonneg_right ha (sq_nonneg V),
    mul_le_mul_of_nonneg_right hμ (sq_nonneg Y)]

/-- The signed determinant really is the angular speed of a differentiable polar
lift. The radial velocity cancels even when the oscillator radius varies. -/
theorem polar_speed_identity {ρ θ : ℝ → ℝ} {s radialSpeed angularSpeed Vdot Ydot : ℝ}
    (hr : ρ s ≠ 0) (hρ : HasDerivAt ρ radialSpeed s)
    (hθ : HasDerivAt θ angularSpeed s)
    (hV : HasDerivAt (fun t => ρ t * Real.cos (θ t)) Vdot s)
    (hY : HasDerivAt (fun t => ρ t * Real.sin (θ t)) Ydot s) :
    angularSpeed = ((ρ s * Real.cos (θ s)) * Ydot - (ρ s * Real.sin (θ s)) * Vdot) /
      ((ρ s * Real.cos (θ s)) ^ 2 + (ρ s * Real.sin (θ s)) ^ 2) := by
  have hden : (ρ s * Real.cos (θ s)) ^ 2 + (ρ s * Real.sin (θ s)) ^ 2 = (ρ s) ^ 2 := by
    rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  rw [hden, eq_div_iff (pow_ne_zero 2 hr), hV.unique (hρ.mul hθ.cos),
    hY.unique (hρ.mul hθ.sin)]
  linear_combination -(ρ s) ^ 2 * angularSpeed * (Real.cos_sq_add_sin_sq (θ s))

/-- A real lifted angle with speed at least `ω > 0` reaches every prescribed level
from its initial value to its guaranteed advance. The crossing time is unique. -/
theorem lifted_angle_crossing {θ : ℝ → ℝ} {T ω level : ℝ} (hT : 0 ≤ T) (hω : 0 < ω)
    (hc : ContinuousOn θ (Icc 0 T)) (hd : DifferentiableOn ℝ θ (Ioo 0 T))
    (hspeed : ∀ s ∈ Ioo 0 T, ω ≤ deriv θ s)
    (hlevel : level ∈ Icc (θ 0) (θ 0 + ω * T)) :
    ∃! t, t ∈ Icc 0 T ∧ θ t = level := by
  have hadvance : θ 0 + ω * T ≤ θ T := by
    rcases eq_or_lt_of_le hT with heq | hpos
    · simp [← heq]
    obtain ⟨s, hs, hmean⟩ := exists_deriv_eq_slope θ hpos hc hd
    rw [sub_zero] at hmean
    have h := (le_div_iff₀ hpos).mp (hmean ▸ hspeed s hs)
    linarith
  have hmono : StrictMonoOn θ (Icc 0 T) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 T) hc
    rw [interior_Icc]
    exact fun s hs => hω.trans_le (hspeed s hs)
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc hT hc ⟨hlevel.1, hlevel.2.trans hadvance⟩
  exact ⟨t, ⟨ht, heq⟩, fun _ hu => hmono.injOn hu.1 ht (hu.2.trans heq.symm)⟩

end MirrorClock
