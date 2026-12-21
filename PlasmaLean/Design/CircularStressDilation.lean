/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStressScale

/-! # Density at zero is invariant under positive dilation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Stress
open Fields Vacuum

open Set MeasureTheory Filter Topology

theorem dilate {T : Set ℝ} (mt : MeasurableSet T)
    (dense : Tendsto (fun h => (volume (T ∩ Ioc 0 h)).toReal / h) (𝓝[>] 0) (𝓝 1))
    {c : ℝ} (pc : 0 < c) :
    Tendsto (fun h => (volume (((fun t => c*t) ⁻¹' T) ∩ Ioc 0 h)).toReal / h)
      (𝓝[>] 0) (𝓝 1) := by
  have lim : Tendsto (fun t => c*t) (𝓝[>] 0) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using! (continuous_const.mul continuous_id : Continuous (fun t : ℝ => c*t)).continuousWithinAt
        (x := 0) (s := Ioi 0) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos pc ht
  apply (dense.comp lim).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  change 0 < h at hh
  have eq : ((fun t => c*t) ⁻¹' T) ∩ Ioc 0 h = (fun t => c*t) ⁻¹' (T ∩ Ioc 0 (c*h)) := by
    ext t
    simp only [mem_inter_iff,mem_preimage,mem_Ioc,mul_le_mul_iff_right₀ pc,
      mul_pos_iff_of_pos_left pc]
  rw [eq,← Measure.map_apply (by fun_prop) (mt.inter measurableSet_Ioc),
    Real.map_volume_mul_left pc.ne',smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _),abs_of_pos (inv_pos.mpr pc)]
  simp only [Function.comp_apply]
  field_simp

end PlasmaLean.Circular.Construction.Flow.Stress
