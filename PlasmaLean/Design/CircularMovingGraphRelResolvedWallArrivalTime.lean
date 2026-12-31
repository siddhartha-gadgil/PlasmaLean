/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallArrivalWindow

/-! # The actual time of first contact in a thermal record -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Interval
namespace WallArrival
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open Orbit.Magnetic
open Rel.Collision (H H_pos H_sq H_lipschitz timelike)

variable {W D : Set Space} {y : SI.System W} {i : Fin 4}
    {m r α M P : ℝ} {p q x : Space} {χ : Space → ℝ}

open TopologicalSpace Bath.Burn.Retain
variable {U : Set Space} {Q : Measure Book} {t : ℝ}

open Classical in
/-- Time on the physical clock including entry and exit.
The value 10 for a nonvisitor is discarded by the visit indicator. -/
def firstTime (U : Set Space) (z : Book) :=
  if z ∈ visitors U then sInf (visits U z) else 10

theorem first_mem {z : Book} (o : IsClosed U) (c : ContinuousOn (travel z) I)
    (h : z ∈ visitors U) : firstTime U z ∈ visits U z := by
  rw [firstTime, ite_eq_left h]
  exact (compact_visits o c).sInf_mem h

theorem first_le {z : Book} (h : t ∈ visits U z) : firstTime U z ≤ t := by
  have j : z ∈ visitors U := ⟨t, h⟩
  rw [firstTime, ite_eq_left j]
  exact csInf_le ⟨0, fun _ e => e.1.1⟩ h

theorem visitors_meas (q : Process D y i Q) (o : IsClosed U) :
    NullMeasurableSet (visitors U) Q := by
  refine (observed_before q o 10).congr (ae_of_all _ fun z => ?_)
  exact ⟨fun ⟨t, j, _⟩ => ⟨t, j⟩, fun ⟨t, e⟩ => ⟨t, e, e.1.2⟩⟩

theorem first_meas (q : Process D y i Q) (o : IsClosed U) :
    AEMeasurable (firstTime U) Q := by
  apply NullMeasurable.aemeasurable
  change Measurable (show NullMeasurableSpace Book Q → ℝ from firstTime U)
  apply measurable_of_Iic
  intro t
  change NullMeasurableSet (firstTime U ⁻¹' Iic t) Q
  rcases le_or_gt 10 t with r | r
  · refine (MeasurableSet.univ.nullMeasurableSet).congr ?_
    filter_upwards [q.histories] with z g
    refine iff_of_true (mem_univ _) ?_
    by_cases m : z ∈ visitors U
    · exact (first_mem o g.1 m).1.2.trans r
    change firstTime U z ≤ t
    rwa [firstTime, ite_eq_right m]
  refine (observed_before q o t).congr ?_
  filter_upwards [q.histories] with z g
  refine ⟨fun ⟨a, h, e⟩ => (first_le h).trans e, ?_⟩
  intro h
  change firstTime U z ≤ t at h
  by_cases m : z ∈ visitors U
  · exact ⟨_, first_mem o g.1 m, h⟩
  rw [firstTime, ite_eq_right m] at h
  exact (r.not_ge h).elim

end WallArrival
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
