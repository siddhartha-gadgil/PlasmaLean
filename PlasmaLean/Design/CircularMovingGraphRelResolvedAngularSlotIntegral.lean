/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularStatic

/-! # The square norm as a sum over species -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

variable {F G : Phase → ℝ} {e R A B : ℝ} {D H I : Space → Space}


def merge (v : Fin 6 → Point → ℝ) (z : Phase) := v z.2.1 (z.1,z.2.2)

theorem slot_mp : MeasurePreserving
    (fun z : Fin 6 × Point => (z.2.1,z.1,z.2.2)) (Measure.count.prod volume) ν := by
  have a := (measurePreserving_prodAssoc (Measure.count : Measure (Fin 6))
    (volume : Measure Space) (volume : Measure Space)).symm _
  exact (measurePreserving_prodAssoc ..).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id _)).comp a)

theorem slot_mem (m : MemLp F 2 ν) (i : Fin 6) : MemLp (slot F i) 2 volume := by
  have a := m.comp_measurePreserving slot_mp
  exact (memLp_two_iff_integrable_sq
    (Measure.ae_count_iff.mp a.aestronglyMeasurable.prodMk_left i)).mpr
      (Measure.ae_count_iff.mp a.integrable_sq.prod_right_ae i)

theorem slot_square (m : MemLp F 2 ν) :
    (∫ z, F z ^ 2 ∂ν) = ∑ i, ∫ y, slot F i y ^ 2 := by
  have a := m.comp_measurePreserving slot_mp
  have h := integral_map slot_mp.measurable.aemeasurable
    (f:=fun z => F z ^ 2) (by rw [slot_mp.map_eq]; exact m.integrable_sq.aestronglyMeasurable)
  rw [slot_mp.map_eq] at h
  exact h.trans ((integral_prod _ a.integrable_sq).trans (integral_count _))

theorem merge_compact {v : Fin 6 → Point → ℝ} (c : ∀ i, HasCompactSupport (v i)) :
    HasCompactSupport (merge v) := by
  let K (i : Fin 6) := (fun y : Point => (y.1,i,y.2)) '' tsupport (v i)
  have h : IsCompact (⋃ i, K i) := isCompact_iUnion fun i =>
    (c i).isCompact.image (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  refine HasCompactSupport.intro h fun z hz => ?_
  by_contra e
  exact hz (mem_iUnion.mpr ⟨z.2.1,(z.1,z.2.2),subset_tsupport _ e,rfl⟩)

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
