/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditSecantEndpoint
public import PlasmaLean.Design.CircularMovingTune

/-! # Uniform derivative cost using the schedule's quadratic rate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric
open scoped Interval

namespace SecantAudit

theorem size {s σ U V r D : ℝ} (run : Schedule s σ (7*D) U V r)
    {C : ℝ} (pu : 0 < U) (pd : 0 < D)
    (tail : 4*run.budget.tailFactor*(7*D)^2 ≤ C*D^2) :
    2*run.budget.D*(7*D) ≤ (C/U)*D := by
  have pos := run.pos 0
  have h := (run.next 0).trans (run.budget.step 0)
  rw [run.initial,pow_zero,mul_one] at h
  have v := div_le_iff₀ (pow_pos pos 24) |>.mp h
  have k : U ≤ run.budget.A := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (7*D)^2)
    exact v.trans (mul_le_of_le_one_right (mul_nonneg run.budget.ha.le (sq_nonneg _))
      (pow_le_one₀ pos.le (run.unit 0)))
  have u : 2*run.budget.D*U ≤ run.budget.tailFactor := by
    have d := run.budget.hd
    unfold Budget.tailFactor
    have e := mul_le_mul_of_nonneg_left k (show 0 ≤ 2*run.budget.D by positivity)
    exact e.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) run.budget.hb) run.budget.ha.le)
  rw [div_mul_eq_mul_div,le_div_iff₀ pu]
  apply le_of_mul_le_mul_right _ pd
  have d := run.budget.hd
  linarith [mul_le_mul_of_nonneg_right u (sq_nonneg D),
    show 0 ≤ run.budget.D*U*D^2 by positivity]

theorem scale {d : Settings} {σ U V D : ℝ} {run : Schedule d.s σ (7*D) U V d.r}
    {A B J Q C m f : ℝ} {w : Allowed (d.plan run) f}
    (cost : MovingCosts w D C m A B J Q)
    (pu : 0 < U) (pd : 0 < D) (pa : 0 ≤ A) :
    2*(d.plan run).run.budget.D*(d.plan run).e ≤ (C/U)*D := by
  apply size run pu pd
  have l : 0 ≤ (w.atStep 0).slope (81*A+81*A) := by
    have g := (w.atStep 0).hp
    unfold Scale.slope
    positivity
  have h := cost.2.2.2.1
  change 2*((w.atStep 0).slope _ * D^2 + 2*run.budget.tailFactor*(7*D)^2) ≤ _ at h
  linarith [mul_nonneg l (sq_nonneg D)]

end SecantAudit
end PlasmaLean.Circular.CoilControl.Newton
