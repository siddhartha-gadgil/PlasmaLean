/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapDefs

/-! # A measurable density-one set of admissible pressure drops -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set MeasureTheory Filter Topology

theorem drop_measure {s : Set ℝ}
    (den : ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝[>] 0,
      volume (s ∩ Ioc 0 h) ≤ ENNReal.ofReal (ε*h)) :
    ∃ T : Set ℝ, MeasurableSet T ∧ T ⊆ Ioi 0 \ s ∧
      Tendsto (fun h => (volume (T ∩ Ioc 0 h)).toReal / h) (𝓝[>] 0) (𝓝 1) := by
  let A := toMeasurable volume s
  have ma : MeasurableSet A := measurableSet_toMeasurable _ _
  refine ⟨Ioi 0 \ A,measurableSet_Ioi.diff ma,?_,?_⟩
  · exact fun _ h => ⟨h.1,fun hs => h.2 (subset_toMeasurable _ _ hs)⟩
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [den (ε/2) (half_pos he),self_mem_nhdsWithin] with h bad hh
  have hp : 0 < h := hh
  have eq : (Ioi 0 \ A) ∩ Ioc 0 h = Ioc 0 h \ A := by
    ext x
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1⟩⟩
  have total := measure_sdiff_add_inter (μ := volume) (Ioc 0 h) ma
  rw [inter_comm,show volume (A ∩ Ioc 0 h) = volume (s ∩ Ioc 0 h) from
    Measure.measure_toMeasurable_inter_of_sfinite measurableSet_Ioc s,
    Real.volume_Ioc,sub_zero] at total
  have valid : volume (Ioc 0 h \ A) ≠ ⊤ :=
    ne_top_of_le_ne_top (show volume (Ioc 0 h) ≠ ⊤ by simp [Real.volume_Ioc])
      (measure_mono sdiff_subset)
  have add := congrArg ENNReal.toReal total
  rw [ENNReal.toReal_add valid (ne_top_of_le_ne_top ENNReal.ofReal_ne_top bad),
    ENNReal.toReal_ofReal hp.le] at add
  have bound := ENNReal.toReal_mono ENNReal.ofReal_ne_top bad
  rw [ENNReal.toReal_ofReal (by positivity)] at bound
  rw [eq,Real.dist_eq,abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ hp]
    nlinarith
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ hp]
    nlinarith [ENNReal.toReal_nonneg (a := volume (s ∩ Ioc 0 h))]

end PlasmaLean.Circular.CoilControl
