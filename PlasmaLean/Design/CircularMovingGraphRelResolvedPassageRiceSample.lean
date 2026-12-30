/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceGrid

/-! # Grid observations avoid the frontier -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
namespace Matched
namespace Resolved
namespace Orbit
namespace Magnetic
namespace Passage

namespace Rice

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain Gross.Tree.Kinetic
open scoped Classical

variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}

open Gross.Tree Grazing

theorem snapshot_null (a : Cuts.Regular A) (D : Set Space) (y : SI.System W)
    (i : Fin 4) (t : ℝ) :
    Kinetic.snapshot D y i t (mark A) = 0 := by
  have u : mark A ⊆ (univ : Set ℝ) ×ˢ (frontier A ×ˢ univ) :=
    fun _ h => ⟨mem_univ _,h,mem_univ _⟩
  have k (r s : ℝ) (f : Kinetic.State → ℝ) :
      Kinetic.weight (Kinetic.box D y i r s) f (mark A) = 0 := by
    apply withDensity_absolutelyContinuous
    apply measure_mono_null u
    have : SFinite (phaseBox D y i) := by unfold phaseBox; infer_instance
    rw [Kinetic.box,Measure.prod_prod,box_null a,mul_zero]
  rw [Kinetic.snapshot,add_apply,sample_null a,zero_add,
    Kinetic.passive,add_apply,k,k,zero_add]

theorem avoid (a : Cuts.Regular A) (p : Kinetic.Process D y i P) {t : ℝ} (u : t ∈ I) :
    ∀ᵐ z ∂P, particlePosition z t ∉ frontier A := by
  have q : P {z | particlePosition z t ∈ frontier A} = 0 := by
    change P ((fun z => travel z t) ⁻¹' mark A) = 0
    have h : Measurable (fun z => travel z t) := recovered_meas.comp measurable_prodMk_right
    rw [← Measure.map_apply h mark_meas,p.snapshot t u,snapshot_null a]
  simpa only [ae_iff,not_not] using q

theorem avoid_grid (a : Cuts.Regular A) (p : Kinetic.Process D y i P) :
    ∀ᵐ z ∂P, ∀ s : Stamp, particlePosition z (instant s) ∉ frontier A :=
  ae_all_iff.mpr fun s => avoid a p s.property

open Mollifier

theorem fraction_eventually (o : IsOpen A) {x : Space} (l : x ∉ frontier A) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), fraction δ A x = A.indicator (fun _ => (1:ℝ)) x := by
  by_cases u : x ∈ A
  · obtain ⟨r,s,t⟩ := Metric.isOpen_iff.mp o _ u
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds s)]
      with δ (p : 0 < δ) v
    rw [Set.indicator_of_mem u]
    exact fraction_inside p ((ball_subset_ball (le_of_lt v)).trans t)
  have g : x ∉ closure A := fun q => l ⟨q,fun e => u (interior_subset e)⟩
  obtain ⟨r,s,t⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl _ g
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds s)]
    with δ (p : 0 < δ) v
  rw [Set.indicator_of_notMem u]
  exact fraction_outside p o.measurableSet
    ((ball_subset_ball (le_of_lt v)).trans (t.trans (compl_subset_compl.mpr subset_closure)))

theorem grid_eventually (o : IsOpen A)
    (h : ∀ s : Stamp, particlePosition z (instant s) ∉ frontier A)
    (n : ℕ) (σ : ℝ) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), changes σ (side A z) n =
      changes 1 (fun t => σ * fraction δ A (particlePosition z t)) n := by
  let J := Finset.range (10*(n+1))
  have p := J.eventually_all.mpr fun j _ =>
    (fraction_eventually o (h (tick n j))).and
       (fraction_eventually o (h (tick n (j+1))))
  filter_upwards [p] with δ l
  unfold changes
  refine Finset.sum_congr rfl fun j m => ?_
  dsimp only
  rw [(l j m).1,(l j m).2,one_mul,mul_sub]
  rfl

end Rice
end Passage
end Magnetic
end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
