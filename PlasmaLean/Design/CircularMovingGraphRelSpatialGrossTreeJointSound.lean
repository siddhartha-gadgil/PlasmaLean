/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointInterior

/-! # Forward subdivision preserves path support and positive duration -/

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


theorem valid_meas : MeasurableSet {a | valid a} :=
  (measurableSet_le (entry_meas.comp measurable_fst.fst).fst measurable_snd.fst).inter
    ((measurableSet_lt measurable_snd.fst measurable_snd.snd).inter
      (measurableSet_le measurable_snd.snd (exit_meas.comp measurable_fst.fst).fst))

theorem bisect_valid [IsFiniteMeasure μ] (m : Measurable r) (h : ∀ᵐ z ∂μ, valid z) :
    ∀ᵐ z ∂bisect r μ, valid z := by
  have e : ∀ᵐ a ∂proposals.prod μ, valid a.2 := Measure.quasiMeasurePreserving_snd.ae h
  unfold bisect
  rw [ae_add_measure_iff,ae_add_measure_iff,
    ae_map_iff measurable_snd.aemeasurable valid_meas,
    ae_map_iff earlier_meas.aemeasurable valid_meas,ae_map_iff later_meas.aemeasurable valid_meas]
  refine ⟨⟨ae_restrict_of_ae e,?_⟩,?_⟩
  · filter_upwards [inside m,ae_restrict_of_ae e] with a i k
    exact ⟨k.1,i.1,i.2.le.trans k.2.2⟩
  filter_upwards [inside m,ae_restrict_of_ae e] with a i k
  exact ⟨k.1.trans i.1.le,i.2,k.2.2⟩

theorem bisect_fst [IsFiniteMeasure μ] (m : Measurable r) :
    (bisect r μ).map Prod.fst =
      μ.map Prod.fst + ((accepted r μ).map Prod.snd).map Prod.fst := by
  have l := congrArg (Measure.map Prod.fst) (retain (μ:=μ) m)
  rw [Measure.map_add _ _ measurable_fst] at l
  rw [bisect,Measure.map_add _ _ measurable_fst,Measure.map_add _ _ measurable_fst,← l,
    Measure.map_map measurable_fst earlier_meas,Measure.map_map measurable_fst later_meas,
    Measure.map_map measurable_fst measurable_snd,Measure.map_map measurable_fst measurable_snd]
  rfl

end Renewal
end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
