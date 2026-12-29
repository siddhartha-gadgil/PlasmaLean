/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedContactLayer

/-! # Terminal and removal positions give no mass to the frontier -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
open MeasureTheory.Measure
namespace Grazing
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t : ℝ}

variable {f g : ℝ → Space} {v : Space}

open Gross.Tree

theorem frontier_null (a : Cuts.Regular A) : volume (frontier A) = 0 := by
  obtain ⟨K,p,h⟩ := a.layer
  have b : Tendsto (fun ε : ℝ => ENNReal.ofReal (K*ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_const_nhds (x:=K) |>.mul
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)))
  refine le_antisymm (ge_of_tendsto b ?_) zero_le
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (one_pos : (0:ℝ) < 1))] with δ (d : 0 < δ) m
  exact (measure_mono (fun x i => mem_thickening_iff.mpr
    ⟨x,i,by rwa [dist_self]⟩)).trans (h δ ⟨d,le_of_lt m⟩)

def mark (A : Set Space) : Set Gross.Tree.Kinetic.State :=
  {s | s.2.1 ∈ frontier A}

theorem mark_meas : MeasurableSet (mark A) :=
  isClosed_frontier.measurableSet.preimage measurable_snd.fst

theorem box_null (a : Cuts.Regular A) (D : Set Space) (y : SI.System W) (i : Fin 4) :
    phaseBox D y i (frontier A ×ˢ univ) = 0 := by
  have k : volume.restrict D (frontier A) = 0 :=
    le_antisymm ((Measure.restrict_le_self _).trans_eq (frontier_null a)) zero_le
  rw [phaseBox,Measure.prod_prod,k,zero_mul]

theorem sample_null (a : Cuts.Regular A) (D : Set Space) (y : SI.System W) (i : Fin 4) (t : ℝ) :
    Gross.Tree.Kinetic.sample D y i t (mark A) = 0 := by
  rw [Gross.Tree.Kinetic.sample,Measure.map_apply measurable_prodMk_left mark_meas,phaseStock]
  apply withDensity_absolutelyContinuous
  have u : (Prod.mk t) ⁻¹' mark A ⊆ frontier A ×ˢ univ := fun _ h => ⟨h,mem_univ _⟩
  exact measure_mono_null u (box_null a D y i)

theorem ends_null (a : Cuts.Regular A) (p : Gross.Tree.Kinetic.Process D y i P) :
    ∀ᵐ z ∂P, (z last).2.1 ∉ frontier A := by
  have q : P {z | (z last).2.1 ∈ frontier A} = 0 := by
    change P ((fun z => z last) ⁻¹' mark A) = 0
    rw [← Measure.map_apply (measurable_pi_apply last) mark_meas,p.removals,add_apply,
      sample_null a,zero_add,Gross.Tree.Kinetic.weight]
    apply withDensity_absolutelyContinuous
    have e : mark A ⊆ (univ : Set ℝ) ×ˢ (frontier A ×ˢ univ) :=
      fun _ h => ⟨mem_univ _,h,mem_univ _⟩
    apply measure_mono_null e
    have : SFinite (phaseBox D y i) := by unfold phaseBox; infer_instance
    rw [Gross.Tree.Kinetic.box,Measure.prod_prod,box_null a,mul_zero]
  simpa only [ae_iff,not_not] using q

end Grazing

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
