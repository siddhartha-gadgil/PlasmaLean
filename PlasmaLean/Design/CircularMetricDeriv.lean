/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMetricBranch


/-! # Momentum derivatives of the metric branch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Real

open Metric Filter

namespace MetricData

theorem derivatives (g : MetricData) {t : ℝ} {z : ℝ × ℝ} {p : ℝ}
    (hc : 0 < g.c z) (hd : 0 < g.disc t z p) :
    HasDerivAt (g.H t z) (g.V t z p) p ∧ HasDerivAt (g.V t z) (g.Q t z p) p := by
  have dd : HasDerivAt (g.disc t z) (-(g.det z*(2*p))) p := by
    simpa using! (((hasDerivAt_id' p).fun_pow 2).const_mul (g.det z)).const_sub
      (g.c z * g.level t z)
  have pr : 0 < g.root t z p := Real.sqrt_pos.mpr hd
  have sq : g.root t z p ^ 2 = g.c z * g.level t z - g.det z * p^2 := Real.sq_sqrt hd.le
  have dr : HasDerivAt (g.root t z) (-(g.det z*p / g.root t z p)) p := by
    convert dd.sqrt hd.ne' using 1
    · rfl
    unfold root
    ring
  constructor
  · convert (((hasDerivAt_id' p).const_mul (g.b z)).fun_sub dr).div_const (g.c z) using 1
    · rfl
    simp [V]
  · convert ((((hasDerivAt_id' p).const_mul (g.det z)).fun_div dr pr.ne').const_add
      (g.b z)).div_const (g.c z) using 1
    · rfl
    unfold Q
    field_simp
    linear_combination -g.det z * sq

end MetricData

end PlasmaLean.Circular.CoilControl.Newton
