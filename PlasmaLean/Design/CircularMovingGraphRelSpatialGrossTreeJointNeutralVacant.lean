/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartReaction

/-! # No initial neutrons in the normalized SI observer -/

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
open Rel.Kernel.Local Rel.Transfer
open Rel.Kernel.Local.Reaction (Outlet takeD takeT outlet_D outlet_T draws)
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic

open Renewal

variable {D W : Set Space} {y z : SI.System W} {i : Fin 4} {P : Parameters} {b : Calibrated}
    {w : ℝ → Space → Mild.Cell} {κ M L : ℝ} {a : State → ℝ}
    {F : Measure Book} {U : Fin 3 → I → Enlarged → ℝ}


variable {A : PhaseMoment.Field Space} {α : Fin 6 → ℝ} {u : Mild.Cell}


theorem neutron_number {v : Cuts.Capped W}
    (e : Daughter v b P w 5 0 κ) (n : NeutronObserver z v κ) (t : ℝ) (x : Space) :
    (z.u 3).number t x = 10^20 * rawCount (w t (Spatial.back x)) 5 := by
  have h : v.number t x = 10^20 * rawCount (w t (Spatial.back x)) 5 := by
    simp only [Cuts.Capped.number,Cuts.Capped.moment,PhaseMoment.mean,part,
      one_mul,PhaseMoment.cap,rawCount]
    rw [← integral_indicator measurableSet_ball,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [e.phase t x] with f j
    exact j.symm
  rw [← h]
  have m : MeasurableEmbedding (fun p : Space => ratio • p) :=
    (Homeomorph.smulOfNeZero ratio ratio_pos.ne').toMeasurableEquiv.measurableEmbedding
  have l := m.integral_map (μ:=PhaseMoment.cap v.R) (fun p => v.f t x (ratio⁻¹ • p))
  rw [cap_scale ratio_pos,integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg ratio_pos.le _))] at l
  simp only [Cuts.Capped.number,Cuts.Capped.moment,PhaseMoment.mean,part,one_mul,n.phase,n.radius,
    dilated,integral_smul]
  simpa only [inv_smul_smul₀ ratio_pos.ne'] using l

theorem started_all (d : Regular D) (p : WeakSDE D y i F U)
    (v : ∀ᵐ x, (y.u i).number 0 x = 0) : started F = enlargedLaw F := by
  apply Measure.restrict_eq_self_of_ae_mem
  apply ae_of_ae_map (f:=entryState ∘ Prod.fst) initialPhase_meas.aemeasurable
    (p:=fun z => 0 < z.1)
  rw [absent_entry p v]
  exact after_start d y i
end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
