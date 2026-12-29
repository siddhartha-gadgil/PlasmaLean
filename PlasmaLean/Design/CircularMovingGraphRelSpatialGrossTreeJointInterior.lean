/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointTrial

/-! # Selected cuts lie strictly inside their parent lifetimes -/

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


theorem proposal_ne (t : ℝ) : ∀ᵐ a ∂proposals, a.1 ≠ t := by
  have e : ∀ᵐ t' : ℝ ∂volume, t' ≠ t := by rw [ae_iff]; simp
  unfold proposals
  exact Measure.ae_smul_measure
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae e)) _

theorem accepted_ne [IsFiniteMeasure μ] {f : Piece → ℝ} (m : Measurable f) :
    ∀ᵐ a ∂accepted r μ, a.1.1 ≠ f a.2 := by
  apply ae_restrict_of_ae
  rw [ae_iff]
  simp only [not_not]
  rw [Measure.prod_apply_symm (s:={a : Attempt | a.1.1 = f a.2}) (measurableSet_eq_fun measurable_fst.fst
    (m.comp measurable_snd))]
  rw [← lintegral_zero (μ:=μ)]
  apply lintegral_congr_ae
  exact ae_of_all _ fun z => by simpa [preimage] using (ae_iff.mp (proposal_ne (f z)))

theorem inside [IsFiniteMeasure μ] (m : Measurable r) :
    ∀ᵐ a ∂accepted r μ, a.2.2.1 < a.1.1 ∧ a.1.1 < a.2.2.2 := by
  filter_upwards [ae_restrict_mem (accepts_meas m),accepted_ne measurable_snd.fst,
    accepted_ne measurable_snd.snd] with a e h k
  exact ⟨lt_of_le_of_ne e.1.1 (Ne.symm h),lt_of_le_of_ne e.1.2 k⟩

end Renewal
end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
