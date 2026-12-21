/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Circular.Rotation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Regularity of the directional response in a cosine well

For β = 2, put t = θ sin s. Both endpoint square roots are absorbed by the
Jacobian, leaving two positive sinc factors for every regular turning angle.
No endpoint bound uniform up to the separatrix is asserted.
-/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Rotation
open Real MeasureTheory Set

/-- The positive factor left after extracting the square of the substitution Jacobian. -/
def factor (θ s : ℝ) := sinc ((θ * sin s + θ)/2) * sinc ((θ * sin s - θ)/2) / 2

/-- No singularity remains, including at the two endpoints of the sine substitution. -/
theorem factor_pos {θ : ℝ} (ht : θ ∈ Ioo 0 π) (s : ℝ) : 0 < factor θ s := by
  have ha := mul_le_mul_of_nonneg_left (sin_le_one s) ht.1.le
  have hb := mul_le_mul_of_nonneg_left (neg_one_le_sin s) ht.1.le
  unfold factor
  apply div_pos _ (by norm_num)
  apply mul_pos <;> apply sinc_pos <;> rw [abs_lt] <;> constructor <;> linarith [ht.1, ht.2]

private theorem sin_eq (x : ℝ) : sin x = sinc x * x := by
  by_cases h : x = 0
  · simp [h]
  rw [sinc_of_ne_zero h, div_mul_cancel₀ _ h]

/-- Endpoint desingularization identity for the cosine well. -/
theorem factor_eq (θ s : ℝ) :
    (2 - cos θ) - (2 - cos (θ * sin s)) = (θ * cos s)^2 * factor θ s := by
  rw [show (2 - cos θ) - (2 - cos (θ * sin s)) = cos (θ * sin s) - cos θ by ring,
    cos_sub_cos, sin_eq ((θ * sin s + θ)/2), sin_eq ((θ * sin s - θ)/2)]
  unfold factor
  rw [mul_pow, show cos s ^ 2 = 1 - sin s ^ 2 by linarith [sin_sq_add_cos_sq s]]
  ring

/-- Regular integrand on a fixed angle interval, extended continuously at both ends. -/
def regular (n a w x y θ s : ℝ) :=
  let t := θ * sin s
  (2*(2-cos θ) - (2-cos t)) / (2 * √(2-cos t) * √(factor θ s)) * X n a w x y t

private theorem cont_regular (n a w x y : ℝ) :
    Continuous (Function.uncurry (fun (θ : Ioo (0:ℝ) π) s => regular n a w x y θ s)) := by
  unfold Function.uncurry regular
  dsimp
  refine Continuous.mul (Continuous.div (by fun_prop) ?_ ?_) ?_
  · unfold factor
    fun_prop
  · intro p
    have h := factor_pos p.1.property p.2
    have hb : 0 < 2 - cos (p.1.val * sin p.2) := by linarith [cos_le_one (p.1.val * sin p.2)]
    positivity
  · unfold X u v
    fun_prop

set_option maxHeartbeats 1600000 in
/-- Substitution removes both singularities and gives the original integral
a genuine integrability proof. -/
theorem regular_substitution (n a w x y : ℝ) {θ : ℝ} (ht : θ ∈ Ioo 0 π) :
    IntervalIntegrable (fun t => weight 2 θ t * X n a w x y t) volume (-θ) θ ∧
    response n a w 2 θ x y = ∫ s in -(π/2)..π/2, regular n a w x y θ s := by
  let f (s : ℝ) := θ * sin s
  let df (s : ℝ) := θ * cos s
  let g (t : ℝ) := weight 2 θ t * X n a w x y t
  have hπ : -(π/2) ≤ π/2 := by linarith [pi_pos]
  have hc : ContinuousOn f (uIcc (-(π/2)) (π/2)) := by unfold f; fun_prop
  have hd (s : ℝ) (_ : s ∈ Ioo (min (-(π/2)) (π/2)) (max (-(π/2)) (π/2))) :
      HasDerivAt f (df s) s := (Real.hasDerivAt_sin s).const_mul θ
  have hp (s : ℝ) (hs : s ∈ Ioo (min (-(π/2)) (π/2)) (max (-(π/2)) (π/2))) :
      0 < df s := by
    rw [min_eq_left hπ, max_eq_right hπ] at hs
    exact mul_pos ht.1 (cos_pos_of_mem_Ioo (by simpa [neg_div] using hs))
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ π/2 := by simp [ae_iff]
  have eq : ∀ᵐ s : ℝ ∂volume, s ∈ uIoc (-(π/2)) (π/2) →
      (g ∘ f) s * df s = regular n a w x y θ s := by
    filter_upwards [hne] with s hs h
    rw [uIoc_of_le hπ] at h
    have hj := hp s (by rw [min_eq_left hπ, max_eq_right hπ]; exact ⟨h.1,h.2.lt_of_ne hs⟩)
    unfold df at hj
    simp only [Function.comp_apply, g, f, df, weight, regular]
    rw [factor_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hj.le]
    rw [mul_left_comm _ (θ * cos s) (√(factor θ s)), mul_comm (θ * cos s) (2 * _ * _),
      ← div_div, mul_right_comm, div_mul_cancel₀ _ hj.ne']
  have hr : Continuous (regular n a w x y θ) :=
    (cont_regular n a w x y).comp (continuous_const.prodMk continuous_id :
      Continuous (fun s : ℝ => ((⟨θ,ht⟩ : Ioo (0:ℝ) π),s)))
  have hi := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg (g := g) hc hd
    (fun s hs => (hp s hs).le)
  have hv := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := g) hc hd
    (fun s hs => (hp s hs).le)
  have hl : f (-(π/2)) = -θ := by simp [f]
  have hu : f (π/2) = θ := by simp [f]
  rw [hl, hu] at hi hv
  have ea : (fun s => (g ∘ f) s * df s) =ᵐ[volume.restrict (uIoc (-(π/2)) (π/2))]
      regular n a w x y θ := (ae_restrict_iff' measurableSet_uIoc).mpr eq
  constructor
  · apply hi.mp
    exact (intervalIntegrable_congr_ae ea).mpr (hr.intervalIntegrable _ _)
  · exact hv.symm.trans (intervalIntegral.integral_congr_ae eq)

/-- Integrability on the full arc at each regular turning height. -/
theorem integrable_response (n a w x y : ℝ) :
    ∀ θ ∈ Ioo 0 π, IntervalIntegrable (fun t => weight 2 θ t * X n a w x y t)
      volume (-θ) θ := fun _ ht => (regular_substitution n a w x y ht).1

/-- Continuous dependence of the directional response on the turning angle. -/
theorem continuous_response (n a w x y : ℝ) :
    ContinuousOn (fun θ => response n a w 2 θ x y) (Ioo 0 π) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (cont_regular n a w x y) (-(π/2)) (π/2)
  exact h.congr (fun θ => (regular_substitution n a w x y θ.property).2.symm)

/-- The concrete circular-axis configuration has an interior zero of both components. -/
theorem exists_low_frequency_zero : ∃ θ ∈ Ioo 0 π, response 3 (5/2) omega 2 θ 1 0 = 0 ∧
    response 3 (5/2) omega 2 θ 0 1 = 0 :=
  low_frequency_zero (integrable_response 3 (5/2) omega 1 0) (continuous_response 3 (5/2) omega 1 0)

end PlasmaLean.Circular.Rotation
