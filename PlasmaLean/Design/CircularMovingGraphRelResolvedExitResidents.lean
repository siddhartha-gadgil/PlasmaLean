/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitOutward

/-! # The population of active histories at a fixed time inside any measured set -/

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
namespace Crossing
variable {U : Space} {ρ t l a b : ℝ} {n : ℕ}

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ}

/-- The phase histories alive in the region at the specified instant. -/
def residents (B : Set Space) (t : ℝ) :=
  {z : Book | t ∈ Icc (z first).1 (z last).1 ∧ particlePosition z t ∈ B}

theorem active_count (h : Gross.Tree.Kinetic.Process D y i P) (ht : t ∈ I)
    {B : Set Space} (m : MeasurableSet B) (j : B ⊆ D) :
    P (residents B t) = ∫⁻ x in B, SI.phase (y.u i) t x univ := by
  let V := {s : Gross.Tree.Kinetic.State | s.2.1 ∈ B}
  let f := V.indicator (1 : Gross.Tree.Kinetic.State → ℝ≥0∞)
  have v : MeasurableSet V := m.preimage measurable_snd.fst
  have l := snapshot y i D t (f:=f) (measurable_const.indicator v)
  have a : Measurable (fun z => travel z t) := recovered_meas.comp measurable_prodMk_right
  rw [← h.active t ht] at l
  unfold f at l
  rw [lintegral_indicator_one v,Measure.map_apply a v,Measure.restrict_apply (v.preimage a),
    inter_comm] at l
  refine l.trans ?_
  have b : (volume.restrict D).restrict B = volume.restrict B := by
    rw [Measure.restrict_restrict m,inter_eq_self_of_subset_left j]
  conv_rhs => rw [← b,← lintegral_indicator m]
  apply lintegral_congr
  intro x
  by_cases s : x ∈ B
  · simp [Set.indicator,V,s]
  simp [Set.indicator,V,s]

end Crossing

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
