/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditSecantPeriod

/-! # Quantitative control of the first angular column -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric
open scoped Interval

namespace SecantAudit

theorem column {d : Budget} {f : ℕ → Label} {X : Label}
    (h : d.Corrections f) (lim : Converges f X) (init : f 0 = Prod.fst) (z : ℝ × ℝ) :
    |1 - fderiv ℝ X z (1,0)| ≤ 2*d.D*d.e 0 := by
  have step (n) : dist (fderiv ℝ (f n) z (1,0)) (fderiv ℝ (f (n+1)) z (1,0)) ≤ d.cost n := by
    have bd := h.step n z
    rw [dist_eq_norm] at bd ⊢
    simpa [Prod.norm_def] using ContinuousLinearMap.le_of_opNorm_le _ bd (1,0)
  have b := dist_le_tsum_of_dist_le_of_tendsto _ step d.summable (lim.slope z (1,0)) 0
  rw [init,hasFDerivAt_fst.fderiv,Real.dist_eq] at b
  refine b.trans ?_
  simp only [zero_add,Budget.cost,tsum_mul_left]
  have t := (newton_decay d.ha d.hb d.hn d.step d.small).2.2
  linarith [mul_le_mul_of_nonneg_left t d.hd]

theorem quotient {E X W b C D : ℝ} (px : 1/2 ≤ X)
    (r : |W-b| ≤ E) (x : |1-X| ≤ D) (c : |b| ≤ C) :
    |W/X-b| ≤ 2*(E+C*D) := by
  have p : 0 < X := by linarith
  rw [show W/X-b = (W-b+b*(1-X))/X by field_simp; ring,abs_div,
    abs_of_pos p,div_le_iff₀ p]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  have h := add_le_add r (mul_le_mul c x (abs_nonneg _) ((abs_nonneg _).trans c))
  exact h.trans (by nlinarith [show 0 ≤ E+C*D from (by positivity : 0 ≤ |W-b|+|b| * |1-X|).trans h])

end SecantAudit
end PlasmaLean.Circular.CoilControl.Newton
