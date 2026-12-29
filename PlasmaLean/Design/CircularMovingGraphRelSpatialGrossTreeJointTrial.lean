/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointPiece

/-! # One uniform time and independent rejection mark -/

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


def proposals : Measure Proposal :=
  ENNReal.ofReal (1/30) •
    ((volume.restrict (Ioc (0:ℝ) 10)).prod (volume.restrict (Ioc (0:ℝ) 3)))

instance : IsProbabilityMeasure proposals := by
  constructor
  rw [proposals,smul_apply,smul_eq_mul,← univ_prod_univ,Measure.prod_prod]
  simp only [Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero]
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 10),← ENNReal.ofReal_mul (by norm_num)]
  norm_num

def accepts (r : State → ℝ) : Set Attempt :=
  {a | a.2 ∈ live a.1.1 ∧ a.1.2 ≤ r (crossing a)}

theorem accepts_meas (m : Measurable r) : MeasurableSet (accepts r) :=
  ((measurableSet_le measurable_snd.snd.fst measurable_fst.fst).inter
    (measurableSet_le measurable_fst.fst measurable_snd.snd.snd)).inter
      (measurableSet_le measurable_fst.snd (m.comp crossing_meas))

def accepted (r : State → ℝ) (μ : Measure Piece) :=
  (proposals.prod μ).restrict (accepts r)

def rejected (r : State → ℝ) (μ : Measure Piece) :=
  (proposals.prod μ).restrict (accepts r)ᶜ

def bisect (r : State → ℝ) (μ : Measure Piece) :=
  (rejected r μ).map Prod.snd + (accepted r μ).map earlier + (accepted r μ).map later

instance [IsFiniteMeasure μ] : IsFiniteMeasure (accepted r μ) := by
  unfold accepted
  infer_instance

instance [IsFiniteMeasure μ] : IsFiniteMeasure (rejected r μ) := by
  unfold rejected
  infer_instance

instance [IsFiniteMeasure μ] : IsFiniteMeasure (bisect r μ) := by
  unfold bisect
  infer_instance

theorem retain [IsFiniteMeasure μ] (m : Measurable r) :
    (rejected r μ).map Prod.snd + (accepted r μ).map Prod.snd = μ := by
  unfold accepted rejected
  rw [add_comm,← Measure.map_add _ _ measurable_snd,Measure.restrict_add_restrict_compl
    (accepts_meas m),Measure.map_snd_prod,measure_univ,one_smul]

end Renewal
end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
