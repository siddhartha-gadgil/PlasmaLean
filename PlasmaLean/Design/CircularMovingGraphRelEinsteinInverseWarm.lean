/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinInverseReading

/-! # Brightness for exact balance on the inverse-frequency branch -/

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

theorem rate_bounds (h : t ∈ Icc 0 10) : rate c t ∈ Icc (0.43:ℝ) 0.48 := by
  have q := gross_bounds c h
  unfold rate
  rw [mem_Icc,le_div_iff₀ mass_pos,div_le_iff₀ mass_pos]
  exact ⟨by linarith only [coefficient_range.1,q.1,mass_bounds.2.1],
    by linarith only [coefficient_range.2,q.2,mass_bounds.1]⟩

theorem rate_pos (h : t ∈ Icc 0 10) : 0 < rate c t :=
  lt_of_lt_of_le (by norm_num) (rate_bounds c h).1

/-- Brightness at the local cold cyclotron frequency which achieves
zero net loss for the inverse-frequency colour. -/
def localTemp (t : ℝ) := gross c t / rate c t

theorem balance (h : t ∈ Icc 0 10) : rate c t * localTemp c t = gross c t :=
  mul_div_cancel₀ _ (rate_pos c h).ne'

theorem temp_bounds (h : t ∈ Icc 0 10) : localTemp c t ∈ Ioo (9:ℝ) 21 := by
  unfold localTemp
  rw [mem_Ioo,lt_div_iff₀ (rate_pos c h),div_lt_iff₀ (rate_pos c h)]
  exact ⟨by linarith only [(gross_bounds c h).1,(rate_bounds c h).2],
    by linarith only [(gross_bounds c h).2,(rate_bounds c h).1]⟩

theorem initial_temp : localTemp c 0 ∈ Ioo (15:ℝ) 16 := by
  have h : (0:ℝ) ∈ Icc 0 10 := by norm_num
  have j := launch_kinetic c
  have l : 510 ≤ mass := mass_bounds.1.le
  have u : mass ≤ 511 := mass_bounds.2.1.le
  have p : 0 ≤ c.k 0 := le_trans (by norm_num) j.1.le
  have r : 0 < coefficient epsVac := lt_of_lt_of_le (by norm_num) coefficient_range.1
  obtain ⟨lo,hi⟩ := kinetic_bounds (c.profile h) mass_pos
  rw [(c.values h).2.1] at lo hi
  have m := mass_pos
  have e : (c.profile h).mean (properSq mass) ∈ Icc (0.1045:ℝ) 0.1107 := by
    constructor
    · apply le_of_mul_le_mul_right _ (pow_pos m 2)
      refine le_trans (b := 0.1045 * 511^2) (by gcongr) ?_
      refine le_trans (b := 26.12*(2*510+26.12)) (by norm_num) (le_trans ?_ lo)
      have := j.1.le
      gcongr
    apply le_of_mul_le_mul_right _ (pow_pos m 2)
    refine hi.trans (le_trans (b := 26.72*(2*511+55)) ?_ ?_)
    · have := j.2.le
      gcongr
    exact le_trans (b:=0.1107*510^2) (by norm_num) (by gcongr)
  have n : 0 ≤ (c.profile h).mean (properSq mass) := le_trans (by norm_num) e.1
  rw [localTemp,mem_Ioo,lt_div_iff₀ (rate_pos c h),div_lt_iff₀ (rate_pos c h),rate,
    gross_eq c h,emission]
  constructor
  · field_simp
    linarith only [e.1,mul_le_mul_of_nonneg_right l n]
  field_simp
  linarith only [e.2,mul_le_mul_of_nonneg_right u n]

end Hue

end Einstein
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
