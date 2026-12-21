/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCorrectionTrace

/-! # Cauchy estimate for the tangent column of the rotation equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open PlasmaLean.Circular.CoilControl.Newton Metric

theorem strip_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : ℂ → E} {b σ A : ℝ} (p : 0 < σ)
    (hf : ∀ z : ℂ, |z.im| < b → DifferentiableAt ℂ F z)
    (bd : ∀ z : ℂ, |z.im| < b → ‖F z‖ ≤ A) {z : ℂ} (hz : |z.im| < b-σ) :
    ‖deriv F z‖ ≤ A/σ := by
  have sub (w : ℂ) (hw : w ∈ closedBall z σ) : |w.im| < b := by
    rw [mem_closedBall,dist_eq_norm] at hw
    have le := (Complex.abs_im_le_norm _).trans hw
    rw [Complex.sub_im] at le
    linarith [abs_sub_abs_le_abs_sub w.im z.im]
  have diff : DifferentiableOn ℂ F (closedBall z σ) :=
    fun w hw => (hf w (sub w hw)).differentiableWithinAt
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le p
    ⟨diff.mono ball_subset_closedBall,diff.continuousOn.mono closure_ball_subset_closedBall⟩
    (fun w hw => bd _ (sub w (sphere_subset_closedBall hw)))

theorem tangent_error {P : Angles → Angles} {X : ℂ → Angles} {Ω b σ A : ℝ}
    (p : 0 < σ) (hx : ∀ z : ℂ, |z.im| < b → DifferentiableAt ℂ X z)
    (hp : ∀ z : ℂ, |z.im| < b → DifferentiableAt ℂ P (X z))
    (bd : ∀ z : ℂ, |z.im| < b → ‖residual P X Ω z‖ ≤ A) {z : ℂ} (hz : |z.im| < b-σ) :
    ‖fderiv ℂ P (X z) (deriv X z) - deriv X (z+Ω)‖ ≤ A/σ := by
  have d (w : ℂ) (hw : |w.im| < b) : HasDerivAt (residual P X Ω)
      (fderiv ℂ P (X w) (deriv X w) - deriv X (w+Ω)) w := by
    have h : HasDerivAt (fun t => X (t+Ω)) (deriv X (w+Ω)) w := by
      have dy := (hx (w+Ω) (by simpa using hw)).hasDerivAt
      simpa using! dy.scomp w ((hasDerivAt_id' w).add_const (Ω:ℂ))
    exact ((hp w hw).hasFDerivAt.comp_hasDerivAt w (hx w hw).hasDerivAt).sub h
  rw [← (d z (by linarith)).deriv]
  exact strip_deriv p (fun w hw => (d w hw).differentiableAt) bd hz

end PlasmaLean.Circular.Construction.Flow.RotationSeries
