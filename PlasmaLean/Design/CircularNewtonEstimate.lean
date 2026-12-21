/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularFrameSolve
public import PlasmaLean.Design.CircularStripBounds
public import PlasmaLean.Theory.Circular.QuadraticRemainder

/-! # Quadratic defect estimates for the circle correction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace CircleEquation

variable {τ s Ω c b ε : ℝ} {E : Plane → Plane} {X W : ℝ → Plane} {ξ h : ℝ → ℝ}

/-- The original and corrected action both lie in the strip. Convexity
controls every point needed for the second derivative estimate. -/
theorem FrameStep.estimate (step : FrameStep τ s Ω c E X W ξ h b)
    (sm : SmallError 2 ε 1 5 E) {t : ℝ}
    (dx : HasDerivAt X (W t) t) (dy : HasDerivAt X (W (t+Ω)) (t+Ω))
    (old : (X t).2 ∈ Icc 1 5) (new : (X t + correction W ξ h t).2 ∈ Icc 1 5) :
    ‖defect τ s Ω (c+b) E (X+correction W ξ h) t‖ ≤
      |ξ t| * ‖deriv (defect τ s Ω c E X) t‖ + s^2 * (ε*‖correction W ξ h t‖^2) := by
  have segment (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) :
      (X t + a • correction W ξ h t).2 ∈ Icc 1 5 := by
    have mem := convex_Icc (1:ℝ) 5 old new (sub_nonneg.mpr ha.2) ha.1 (sub_add_cancel 1 a)
    simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul] at mem ⊢
    convert mem using 1
    ring
  have q := quadratic_remainder_of_second
    (fun a ha => (sm.second _ (segment a ha)).1)
    (fun a ha => (sm.second _ (segment a ha)).2)
  rw [step.error dx dy ((sm.second _ old).1.differentiableAt (by norm_num))]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg s)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left q (sq_nonneg s))

/-- A single common correction scale bounds the new residual. The
derivative of the old residual must be controlled on this scale too. -/
theorem FrameStep.quadratic (step : FrameStep τ s Ω c E X W ξ h b)
    (sm : SmallError 2 ε 1 5 E) (he : ε ≤ 1) {t : ℝ}
    (dx : HasDerivAt X (W t) t) (dy : HasDerivAt X (W (t+Ω)) (t+Ω))
    (old : (X t).2 ∈ Icc 1 5) (new : (X t + correction W ξ h t).2 ∈ Icc 1 5)
    {a : ℝ} (cx : |ξ t| ≤ a) (cv : ‖correction W ξ h t‖ ≤ a)
    (cd : ‖deriv (defect τ s Ω c E X) t‖ ≤ s^2*a) :
    ‖defect τ s Ω (c+b) E (X+correction W ξ h) t‖ ≤ s^2 * (2*a^2) := by
  have ha := (norm_nonneg _).trans cv
  apply (step.estimate sm dx dy old new).trans
  have v := (mul_le_of_le_one_left (sq_nonneg _) he).trans (pow_le_pow_left₀ (norm_nonneg _) cv 2)
  exact (add_le_add (mul_le_mul cx cd (norm_nonneg _) ha)
    (mul_le_mul_of_nonneg_left v (sq_nonneg s))).trans_eq (by ring)

end CircleEquation
end PlasmaLean.Circular.Construction.Flow
