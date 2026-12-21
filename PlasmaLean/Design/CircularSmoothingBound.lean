/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSmoothing

/-! # Defect bounds for convolution-smoothed circle corrections -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace CircleEquation

variable {τ s Ω c b ε : ℝ} {E : Plane → Plane} {X W : ℝ → Plane} {ξ h : ℝ → ℝ}

theorem Kernel.bound (S : Kernel) {f : ℝ → Plane} {M K : ℝ}
    (hk : ∀ x, |S.k x| ≤ K/(2*π)) (hf : ∀ x, ‖f x‖ ≤ M) (t : ℝ) :
    ‖S.apply f t‖ ≤ K*M := by
  have h (u : ℝ) (_ : u ∈ Icc 0 (2*π)) : ‖S.k u • f (t+u)‖ ≤ K/(2*π)*M := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (hk u) (hf _) (norm_nonneg _) ((abs_nonneg _).trans (hk u))
  have le := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := 2*π) (f := fun u => S.k u • f (t+u))
    (by rw [uIoc_of_le Real.two_pi_pos.le]; exact fun u hu => h u (Ioc_subset_Icc_self hu))
  rw [sub_zero,abs_of_pos Real.two_pi_pos] at le
  exact le.trans_eq (by field_simp)

theorem linear_diff (sm : SmallError 2 ε 1 5 E) {t : ℝ} (old : (X t).2 ∈ Icc 1 5)
    (u v : ℝ → Plane) :
    ‖linearPart τ E X u t - linearPart τ E X v t‖ ≤ (|τ|+ε)*‖u t-v t‖ := by
  have dl := (sm.global _ old).2 1 (by norm_num)
  rw [norm_iteratedFDeriv_one] at dl
  unfold linearPart
  rw [add_sub_add_comm,← map_sub,add_mul]
  apply (norm_add_le _ _).trans
  refine add_le_add ?_ ((fderiv ℝ E (X t)).le_of_opNorm_le dl.le _)
  have a := mul_le_mul_of_nonneg_left (norm_snd_le (u t-v t)) (abs_nonneg τ)
  simpa [Prod.norm_def,← mul_sub,abs_mul] using And.intro a (mul_nonneg (abs_nonneg τ) (norm_nonneg (u t-v t)))

theorem FrameStep.smoothing_bound (step : FrameStep τ s Ω c E X W ξ h b)
    (sm : SmallError 2 ε 1 5 E) (dx : ∀ t, HasDerivAt X (W t) t)
    (cv : Continuous (correction W ξ h))
    (cl : Continuous (linearPart τ E X (correction W ξ h)))
    (cj : Continuous (tangentError (defect τ s Ω c E X) ξ))
    (S : Kernel) (old : ∀ t, (X t).2 ∈ Icc 1 5)
    {t : ℝ} (new : (X t + S.apply (correction W ξ h) t).2 ∈ Icc 1 5) :
    let R := defect τ s Ω c E X
    let v := correction W ξ h
    let L := linearPart τ E X v
    ‖defect τ s Ω (c+b) E (X + S.apply v) t‖ ≤
      ‖R t-S.apply R t‖ + ‖S.apply (tangentError R ξ) t‖ +
      s^2*((|τ|+ε)*‖S.apply v t-v t‖ + ‖L t-S.apply L t‖ + ε*‖S.apply v t‖^2) := by
  let v := correction W ξ h
  have segment (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) :
      (X t + a • S.apply v t).2 ∈ Icc 1 5 := by
    have mem := convex_Icc (1:ℝ) 5 (old t) new (sub_nonneg.mpr ha.2) ha.1 (sub_add_cancel 1 a)
    simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul,v] at mem ⊢
    convert mem using 1
    ring
  have q := quadratic_remainder_of_second (fun a ha => (sm.second _ (segment a ha)).1)
    (fun a ha => (sm.second _ (segment a ha)).2)
  have de (x) := (sm.second _ (old x)).1.differentiableAt (by norm_num : (2:WithTop ℕ∞) ≠ 0)
  dsimp only
  rw [step.smoothed dx de cv cl cj]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg s)]
  apply add_le_add (norm_add_le _ _)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg s)
  apply (norm_add_le _ _).trans
  refine add_le_add ?_ q
  exact (norm_sub_le_norm_sub_add_norm_sub _ (linearPart τ E X v t) _).trans
    (add_le_add (linear_diff (τ := τ) sm (old t) _ _) le_rfl)

end CircleEquation
end PlasmaLean.Circular.Construction.Flow
