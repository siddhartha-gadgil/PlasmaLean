/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointOccupation

/-! # The maintained law during subdivision -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic.Joint
open ProbabilityTheory
open scoped ProbabilityTheory

namespace Renewal

variable {D W : Set Space} {y : SI.System W} {i : Fin 4} {F : Measure Book}
    {U : Fin 3 → I → Enlarged → ℝ}

variable {r : State → ℝ} {μ : Measure Piece} {t : ℝ}


/-- The same Brownian histories, partitioned into strictly positive
live pieces. Each split contributes the same measure to the two
endpoint balances and leaves all phase occupations unchanged. -/
structure Partition (D : Set Space) (y : SI.System W) (i : Fin 4) (F : Measure Book)
    (C : Measure State) (μ : Measure Piece) : Prop where
  finite : IsFiniteMeasure μ
  supported : μ.map Prod.fst ≪ enlargedLaw F
  lengths : ∀ᵐ z ∂μ, valid z
  phase : ∀ t ∈ I, (μ.restrict (live t)).map (atTime t) = sample D y i t
  starts : μ.map launch = sample D y i 0 + created D y i + C
  exits : μ.map finish = sample D y i 10 + removed D y i + C

def whole (F : Measure Book) := (enlargedLaw F).map initial

theorem whole_phase (p : WeakSDE D y i F U) {t : ℝ} (j : t ∈ I) :
    ((whole F).restrict (live t)).map (atTime t) = sample D y i t := by
  let A := {z : Book | t ∈ Icc (z first).1 (z last).1}
  have a : MeasurableSet A :=
    (measurableSet_le entry_meas.fst measurable_const).inter
      (measurableSet_le measurable_const exit_meas.fst)
  have b : Measurable (fun z : Book => travel z t) :=
    recovered_meas.comp (measurable_id.prodMk measurable_const)
  rw [whole,Measure.restrict_map initial_meas (live_meas t),
    Measure.map_map (atTime_meas _) initial_meas]
  change ((enlargedLaw F).restrict (Prod.fst ⁻¹' A)).map ((fun z => travel z t) ∘ Prod.fst) = _
  rw [← Measure.map_map b measurable_fst,← Measure.restrict_map measurable_fst a,p.projection]
  exact p.active t j

theorem whole_endpoints (d : Regular D) (p : WeakSDE D y i F U) :
    (whole F).map launch = F.map entryState ∧ (whole F).map finish = F.map exitState := by
  have e := (duration d p.toProcess).and p.toProcess.histories
  rw [← p.projection] at e
  have l := ae_of_ae_map measurable_fst.aemeasurable e
  have h {f : Book → State} (j : Measurable f) :
      (enlargedLaw F).map (f ∘ Prod.fst) = F.map f := by
    rw [← Measure.map_map j measurable_fst,p.projection]
  rw [whole,Measure.map_map launch_meas initial_meas,Measure.map_map finish_meas initial_meas,
    ← h entry_meas,← h exit_meas]
  refine ⟨Measure.map_congr ?_,Measure.map_congr ?_⟩
  · exact l.mono fun _ h => h.2.2.2.2.1 _ ⟨h.1.1,le_rfl⟩
  exact l.mono fun _ h => h.2.2.2.2.2.1 _ ⟨le_rfl,h.1.2.2⟩

end Renewal
end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
