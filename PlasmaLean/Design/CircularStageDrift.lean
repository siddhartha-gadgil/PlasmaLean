/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStage
public import PlasmaLean.Design.CircularSmoothingBound

/-! # Scaled shift of the Newton correction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.CircleEquation
open Real Set

/-- Cancellation of the nonlinear remainder expresses the shift using
only the residual, the linear term and the translated-frame errors. -/
theorem FrameStep.drift_identity {τ s Ω c b : ℝ} {E : Plane → Plane}
    {X W : ℝ → Plane} {ξ h : ℝ → ℝ} (step : FrameStep τ s Ω c E X W ξ h b)
    (dx : ∀ t, HasDerivAt X (W t) t) (t : ℝ) (de : DifferentiableAt ℝ E (X t)) :
    let v := correction W ξ h
    let R := defect τ s Ω c E X
    v (t+Ω) - v t = R t + s^2 • linearPart τ E X v t -
      tangentError R ξ t - (s^2*b) • up := by
  have e := step.error (dx t) (dx _) de
  change defect τ s Ω (c+b) E (X+correction W ξ h) t =
    tangentError (defect τ s Ω c E X) ξ t + s^2 • remainder E X (correction W ξ h) t at e
  rw [change_defect,smul_add] at e
  dsimp only
  linear_combination (norm := abel) -e

/-- The scaled shift stays bounded without dividing an unscaled correction
estimate by the small twist parameter. -/
theorem FrameStep.drift_bound {τ s r δ ε c b : ℝ} {E : Plane → Plane} {k : ℕ}
    {Y W : ℝ → Plane} {ξ h : ℝ → ℝ}
    (st : Stage τ s r δ E k Y c) (step : FrameStep τ s (shift τ s r) c E (embed r Y) W ξ h b)
    (hk : 2^64 ≤ k) (hd : δ ≤ 1/2) (hr : r ∈ Icc 2 4) (hs : s ≠ 0)
    (ht : |τ|+ε ≤ (k:ℝ)) (sm : SmallError 2 ε 1 5 E)
    (dx : ∀ t, HasDerivAt (embed r Y) (W t) t)
    (bv : ∀ t, ‖correction W ξ h t‖ ≤ 1/(k:ℝ)^52) (bb : |b| ≤ 1/(k:ℝ)^52)
    (bj : ∀ t, ‖tangentError (defect τ s (shift τ s r) c E (embed r Y)) ξ t‖ ≤
      s^2*(1/(k:ℝ)^104)) (t : ℝ) :
    ‖drift s (shift τ s r) (correction W ξ h) t‖ ≤ (k:ℝ) := by
  let X := embed r Y
  let v := correction W ξ h
  let R := defect τ s (shift τ s r) c E X
  have old : (X t).2 ∈ Icc 1 5 := st.action hd hr t
  have de : DifferentiableAt ℝ E (X t) := (sm.second _ old).1.differentiableAt (by norm_num)
  have k4 : (4:ℝ) ≤ k := by exact_mod_cast (show 4 ≤ k by omega)
  have k1 : (1:ℝ) ≤ k := by linarith
  have kp : (0:ℝ) < k := by linarith
  have small (n : ℕ) : 1/(k:ℝ)^n ≤ 1 := one_div_le_one_div_of_le one_pos
    (one_le_pow₀ k1) |>.trans (by norm_num)
  have hl : ‖linearPart τ E X v t‖ ≤ 1 := by
    have hl' := linear_diff (τ := τ) (X := X) sm old v (fun _ => 0)
    have h0 : linearPart τ E X (fun _ => 0) t = 0 := by simp [linearPart]
    rw [h0,sub_zero,sub_zero] at hl'
    refine hl'.trans ((mul_le_mul ht (bv t) (norm_nonneg _) kp.le).trans ?_)
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
    simpa using pow_le_pow_right₀ k1 (show 1 ≤ 52 by norm_num)
  have hR : ‖R t‖ ≤ s^2 := (st.residual t).trans
    (mul_le_of_le_one_right (sq_nonneg s) (small 64))
  have hL : ‖s^2 • linearPart τ E X v t‖ ≤ s^2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg s)]
    exact mul_le_of_le_one_right (sq_nonneg s) hl
  have hJ : ‖tangentError R ξ t‖ ≤ s^2 := (bj t).trans
    (mul_le_of_le_one_right (sq_nonneg s) (small 104))
  have hB : ‖(s^2*b) • up‖ ≤ s^2 := by
    rw [norm_smul,show ‖up‖ = 1 by simp [up,Prod.norm_def],mul_one,Real.norm_eq_abs,
      abs_mul,abs_of_nonneg (sq_nonneg s)]
    exact mul_le_of_le_one_right (sq_nonneg s) (bb.trans (small 52))
  rw [drift,step.drift_identity dx t de,norm_smul,norm_inv,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg s),inv_mul_le_iff₀ (sq_pos_of_ne_zero hs)]
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hR hL)) hJ))
    hB).trans ?_)
  linarith [mul_le_mul_of_nonneg_left k4 (sq_nonneg s)]

end PlasmaLean.Circular.Construction.Flow.CircleEquation
