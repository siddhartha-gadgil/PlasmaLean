/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularFrameTaylor


/-! # Displacement and Taylor remainder in the moving frame -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open Real PlasmaLean.Circular.CoilControl.Newton

def moveCost (M K : ℝ) := M * (48*tangentCost K + normalCost K)

theorem move_bound {M K e σ : ℝ} (pm : 0 ≤ M) (pk : 0 < K) (pe : 0 ≤ e)
    (ps : 0 < σ) (u : σ ≤ 1) {A : Angles →L[ℂ] Angles} (ba : ‖A‖ ≤ M)
    {ξ η : ℂ} (bx : ‖ξ‖ ≤ 48*tangentCost K*e/σ^4) (by' : ‖η‖ ≤ normalCost K*e/σ^2) :
    ‖A (ξ,η)‖ ≤ moveCost M K * e/σ^4 := by
  have pn : 0 ≤ normalCost K := by unfold normalCost; positivity
  have pt : 0 ≤ tangentCost K := by unfold tangentCost; positivity
  have by4 : ‖η‖ ≤ normalCost K*e/σ^4 :=
    by'.trans (div_le_div_of_nonneg_left (mul_nonneg pn pe) (by positivity)
      (pow_le_pow_of_le_one ps.le u (by norm_num)))
  refine (A.le_of_opNorm_le ba (ξ,η)).trans ?_
  rw [Prod.norm_def,moveCost,mul_assoc M, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ pm
  rw [add_mul,add_div]
  exact max_le (bx.trans (le_add_of_nonneg_right (by positivity)))
    (by4.trans (le_add_of_nonneg_left (by positivity)))

theorem move_error {M K e σ γ J : ℝ} {P : Angles → Angles} {x h : Angles}
    (pg : 0 ≤ γ) (pj : 0 ≤ J) (ps : 0 < σ) (bh : ‖h‖ ≤ moveCost M K * e/σ^4)
    (diff : ∀ y ∈ segment ℝ x (x+h), DifferentiableAt ℂ P y ∧
      DifferentiableAt ℂ (fderiv ℂ P) y)
    (bd : ∀ y ∈ segment ℝ x (x+h), ‖fderiv ℂ (fderiv ℂ P) y‖ ≤ γ*J) :
    ‖P (x+h) - (P x + fderiv ℂ P x h)‖ ≤ γ*e^2*(J*(moveCost M K)^2)/σ^8 := by
  have lip := lip_of_second (fun y hy => (diff y hy).2) bd
  have pj' := mul_nonneg pg pj
  refine (taylor_estimate (fun y hy => (diff y hy).1) lip pj').trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) bh 2) pj').trans_eq ?_)
  field_simp

end PlasmaLean.Circular.Construction.Flow.RotationSeries
