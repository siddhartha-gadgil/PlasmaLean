/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGyroEmission

/-! # Cooling available for replacing part of the prescribed heat sink -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open GraphMetric GraphMetric.Cuts Mild.Pulse.Spatial

namespace Gyro

variable (c : Control) {t : ℝ}

/-- The switch leaves a positive margin even after allowing the
maximum excess slope and the full fast pressure stock. -/
theorem cooling_floor (h : t ∈ Icc 0 10) : 8.81 < c.C t := by
  have s : c.slope ∈ Ioo 1 1.09 := c.p.slope
  have w := c.s.transferred h
  have r := (c.r.intensity t h).1
  have d : -23.43 < c.r.pressure t-3*c.s.weight t := by
    linarith only [r,(c.r.bounds t h).2.1,w.2.1,w.2.2.1]
  have y : 0 ≤ c.slope-1 := sub_nonneg.mpr s.1.le
  have a := mul_le_mul_of_nonneg_left d.le y
  linarith only [s.2,r,a,c.cooling_rate h]

/-- Only the initial value is needed to exclude a proposed law holding
throughout the whole pulse. -/
theorem cooling_launch : c.C 0 < 25.52 := by
  have h : (0:ℝ) ∈ Icc 0 10 := by norm_num
  have a := (c.switch h).2
  have r := c.r.bounds 0 h
  have s : c.slope ∈ Ioo 1 1.09 := c.p.slope
  have p : 0 ≤ c.slope := by linarith only [s.1]
  have j := mul_le_mul_of_nonneg_left
    (show c.r.pressure 0-c.r.loss 0 ≤ 3590*0.00652 from by
      linarith only [r.1,r.2.2.1,r.2.2.2.1,(c.r.intensity 0 h).1]) p
  unfold Control.power Control.heat Control.G Control.transfer at a
  rw [c.s.ze,c.s.zw,c.s.zf] at a
  linarith only [a,j,s.2,(c.radiation_tight h).1]

end Gyro
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
