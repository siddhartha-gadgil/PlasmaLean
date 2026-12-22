/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingComplexGauge

/-! # Real momentum control and the shifted metric discriminant -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval NNReal

open Metric




open JetData






theorem flat_momentum {q : Plan} {z : ℝ × ℝ} {v : State5} {t : ℂ}
    (near : dist v ((flatLift t).state (embedPoint z)) ≤ q.r/2) :
    |(Setup.momentum v).re| ≤ q.r := by
  rw [flat_state] at near
  simp only [Prod.dist_eq,max_le_iff,dist_zero_right] at near
  have j := near.2.2.1
  rw [dist_eq_norm] at j
  have lb : 1/2 ≤ ‖v.2.2.1‖ := by
    have e := norm_sub_norm_le (1:ℂ) v.2.2.1
    rw [norm_one,norm_sub_rev] at e
    linarith [q.cap]
  apply (Complex.abs_re_le_norm _).trans
  rw [Setup.momentum,norm_div,div_le_iff₀ (by linarith)]
  exact near.2.2.2.2.trans (by linarith [mul_le_mul_of_nonneg_left lb q.hr.le])

def MetricData.ShiftMargin (g : MetricData) (t R r : ℝ) (F : Label) :=
  ∀ z p, |p| ≤ R → (z,p + fderiv ℝ F z (1,0)) ∈ g.safe t r

end PlasmaLean.Circular.CoilControl.Newton
