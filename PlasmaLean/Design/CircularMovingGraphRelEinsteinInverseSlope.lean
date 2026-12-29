/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinInverseWarm

/-! # Time variation of balanced inverse-frequency brightness -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open GraphMetric GraphMetric.Cuts Mild.Pulse.Spatial

namespace Einstein

open Gyro Filter Topology

namespace Hue

variable (c : Control) {t : ℝ}

theorem differentiate_rate (h : t ∈ Icc 0 10) :
    HasDerivAt (rate c) ((5*(contrast c*c.G t/18))/mass) t :=
  (((gross_rate c h).const_mul 5).const_add (3*coefficient epsVac)).div_const _

theorem rate_continuous : ContinuousOn (rate c) (Icc 0 10) :=
  fun _ h => (differentiate_rate c h).continuousAt.continuousWithinAt

def derivative (t : ℝ) :=
  3*coefficient epsVac/mass * (contrast c*c.G t/18) / (rate c t)^2

theorem differentiate (h : t ∈ Icc 0 10) :
    HasDerivAt (localTemp c) (derivative c t) t := by
  convert (gross_rate c h).div (differentiate_rate c h) (rate_pos c h).ne' using 1
  · rfl
  unfold derivative rate
  ring

theorem speed (h : t ∈ Icc 0 10) : |derivative c t| ≤ 17 := by
  have q : 0 < coefficient epsVac := lt_of_lt_of_le (by norm_num) coefficient_range.1
  have a := rate_pos c h
  have y := mass_pos
  rw [derivative,abs_div,abs_mul,abs_of_pos (show 0 < 3*coefficient epsVac/mass by positivity),
    abs_of_pos (sq_pos_of_pos a)]
  have l := (rate_bounds c h).1
  have m := mass_bounds.1.le
  have u := coefficient_range.2
  have v := gross_slope c h
  refine le_trans (b := 3*66.1/510*8/0.43^2) ?_ (by norm_num)
  gcongr

end Hue

end Einstein
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
