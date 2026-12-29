/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinTemperature

/-! # Slope of the observed cyclotron emission -/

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

variable {cap P : ℝ} (w : Profile mass cap)

theorem calibrated_range (h : w.pressure = P) (p : 0 ≤ P) (a : 0 ≤ cap) :
    coefficient epsVac * w.mean (properSq mass) ∈
      Icc (66 * (2*(510+P)*P/511^2)) (66.1 * (2*((511+cap)/510^2)*P)) := by
  have b := lower w mass_pos p h.ge
  have c := upper w mass_pos
  rw [h] at c
  have l : 510 ≤ mass := mass_bounds.1.le
  have u : mass ≤ 511 := mass_bounds.2.1.le
  have r := mass_pos
  have i := coefficient_range.1
  have j := coefficient_range.2
  have f : 0 ≤ coefficient epsVac := le_trans (by norm_num) i
  constructor
  · refine mul_le_mul i (le_trans ?_ b) (by positivity) f
    gcongr
  refine (mul_le_mul_of_nonneg_left c f).trans ?_
  gcongr

variable (c : Control) {t : ℝ}

def contrast := coefficient epsVac *
  (c.p.high.mean (properSq mass) - c.p.low.mean (properSq mass))

theorem contrast_bounds : contrast c ∈ Icc (4.9:ℝ) 5.5 := by
  have a := calibrated_range c.p.low c.p.lo (by norm_num) (by norm_num)
  have b := calibrated_range c.p.high c.p.hi (by norm_num) (by norm_num)
  rw [contrast,mul_sub]
  exact ⟨by linarith only [a.2,b.1],by linarith only [a.1,b.2]⟩

theorem gross_rate (h : t ∈ Icc 0 10) :
    HasDerivAt (gross c) (contrast c * c.G t / 18) t := by
  have j := ((c.du h).sub_const 13).div_const 18
  have b := (((j.const_sub 1).mul_const (c.p.low.mean (properSq mass))).add
    (j.mul_const (c.p.high.mean (properSq mass)))).const_mul (coefficient epsVac)
  convert b using 1
  · rfl
  unfold contrast
  ring

theorem G_bound (h : t ∈ Icc 0 10) : |c.G t| ≤ 26 := by
  have j := Grey.slope c h
  rw [abs_mul] at j
  exact le_trans (le_mul_of_one_le_left (abs_nonneg (c.G t))
    ((show 1 ≤ c.slope from c.p.slope.1.le).trans (le_abs_self _))) j

theorem gross_slope (h : t ∈ Icc 0 10) : |contrast c * c.G t / 18| ≤ 8 := by
  rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 18),
    abs_of_pos (lt_of_lt_of_le (by norm_num) (contrast_bounds c).1)]
  exact (div_le_div_of_nonneg_right
    (mul_le_mul (contrast_bounds c).2 (G_bound c h) (abs_nonneg _) (by norm_num))
    (by norm_num : (0:ℝ) ≤ 18)).trans (by norm_num)

end Einstein
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
