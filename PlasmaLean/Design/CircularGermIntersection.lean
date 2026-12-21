/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGermSelection


/-! # Intersecting two pressure sets of right density one -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Real

open Metric Filter

open Set Filter Topology MeasureTheory

theorem density_inter {T U : Set ℝ} (_mt : MeasurableSet T) (mu : MeasurableSet U)
    (ht : Tendsto (fun h => (volume (T ∩ Ioc 0 h)).toReal / h) (𝓝[>] 0) (𝓝 1))
    (hu : Tendsto (fun h => (volume (U ∩ Ioc 0 h)).toReal / h) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun h => (volume ((T ∩ U) ∩ Ioc 0 h)).toReal / h) (𝓝[>] 0) (𝓝 1) := by
  have low := (ht.add hu).sub_const 1
  norm_num at low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low ht ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have ph : 0 < h := hh
    have fin : volume (Ioc 0 h) ≠ ⊤ := by simp
    have e := measureReal_union_add_inter (μ := volume) (mu.inter measurableSet_Ioc)
      (measure_ne_top_of_subset (inter_subset_right (s := T)) fin)
      (measure_ne_top_of_subset inter_subset_right fin)
    have b := measureReal_mono (union_subset (inter_subset_right (s := T))
      (inter_subset_right (s := U))) fin
    rw [Real.volume_real_Ioc,sub_zero,max_eq_left ph.le] at b
    rw [show (T ∩ Ioc 0 h) ∩ (U ∩ Ioc 0 h) = T ∩ U ∩ Ioc 0 h by grind] at e
    rw [← add_div,← div_self ph.ne',← sub_div]
    exact div_le_div_of_nonneg_right (by unfold Measure.real at *; linarith) ph.le
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have fin : volume (Ioc 0 h) ≠ ⊤ := by simp
    exact div_le_div_of_nonneg_right (measureReal_mono
      (show T ∩ U ∩ Ioc 0 h ⊆ T ∩ Ioc 0 h by grind) (measure_ne_top_of_subset inter_subset_right fin))
      (le_of_lt (show 0 < h from hh))

end PlasmaLean.Circular.CoilControl.Newton
