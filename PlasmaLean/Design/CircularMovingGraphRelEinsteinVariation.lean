/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinSlope

/-! # Rates of change of the brightness threshold and the Einstein coefficient -/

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

variable (c : Control) {t : ℝ}

def change (t : ℝ) := coefficient epsVac * (3*(c.slope * c.G t) + 2*c.G t) / mass^2

theorem response_rate (h : t ∈ Icc 0 10) : HasDerivAt (response c) (change c t) t :=
  ((((c.dk h).const_add mass).const_mul 3).add ((c.du h).const_mul 2) |>.const_mul
    (coefficient epsVac)).div_const _

theorem response_continuous : ContinuousOn (response c) (Icc 0 10) :=
  fun _ h => (response_rate c h).continuousAt.continuousWithinAt

theorem response_slope (h : t ∈ Icc 0 10) : |change c t| ≤ 0.034 := by
  have p : 0 < coefficient epsVac := lt_of_lt_of_le (by norm_num) coefficient_range.1
  have z : |3*(c.slope * c.G t) + 2*c.G t| ≤ 130 := by
    rcases abs_le.mp (Grey.slope c h) with ⟨a,b⟩
    rcases abs_le.mp (G_bound c h) with ⟨l,u⟩
    exact abs_le.mpr ⟨by linarith only [a,l],by linarith only [b,u]⟩
  rw [change,abs_div,abs_mul,abs_of_pos p,abs_of_pos (pow_pos mass_pos 2)]
  refine le_trans (b := 66.1 * 130 / 510^2) ?_ (by norm_num)
  have m : 510 ≤ mass := mass_bounds.1.le
  have j := coefficient_range.2
  gcongr

def speed (t : ℝ) :=
  (contrast c * c.G t / 18 - temperature c t * change c t) / response c t

theorem temperature_rate (h : t ∈ Icc 0 10) :
    HasDerivAt (temperature c) (speed c t) t := by
  have p := response_pos c h
  have g := (gross_rate c h).div (response_rate c h) p.ne'
  convert g using 1
  · rfl
  unfold speed temperature
  field_simp

theorem temperature_slope (h : t ∈ Icc 0 10) : |speed c t| ≤ 22 := by
  have p := temperature_pos c h
  have j := mul_le_mul (temperature_bounds c h).2.le
    (response_slope c h) (abs_nonneg _) (by norm_num)
  rw [speed,abs_div,abs_of_pos (response_pos c h),div_le_iff₀ (response_pos c h)]
  apply le_trans (abs_sub _ _)
  rw [abs_mul,abs_of_pos p]
  linarith only [gross_slope c h,j,(response_bounds c h).1]

end Einstein
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
