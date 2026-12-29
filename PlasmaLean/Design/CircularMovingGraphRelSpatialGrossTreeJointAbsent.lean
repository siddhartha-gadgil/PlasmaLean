/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointHeat

/-! # Empty initial phase stocks and the thermal entry law -/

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


theorem sample_absent (v : ∀ᵐ x, (y.u i).number 0 x = 0) (D : Set Space) :
    sample D y i 0 = 0 := by
  have l : phaseStock D y i 1 0 = 0 := by
    apply Measure.measure_univ_eq_zero.mp
    rw [phaseStock,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      phaseBox,lintegral_prod _
        (density_meas y i (h:=1) contDiff_const 0).ennreal_ofReal.aemeasurable,
      ← lintegral_zero (μ:=volume.restrict D)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae v] with x k
    have m : Measurable ((y.u i).f 0 x) :=
      (y.u i).density.comp ((measurable_const (a := ((0:ℝ),x))).prodMk measurable_id)
    have j : Integrable ((y.u i).f 0 x) (PhaseMoment.cap (y.u i).R) := by
      apply (integrable_const (y.u i).M).mono' m.aestronglyMeasurable
      filter_upwards [(y.u i).bd 0 x] with p b
      exact (Real.norm_of_nonneg b.1.1).le.trans b.1.2
    have : IsFiniteMeasure (SI.phase (y.u i) 0 x) :=
      isFiniteMeasure_withDensity_ofReal j.hasFiniteIntegral
    rw [SI.phase_number, measureReal_eq_zero_iff] at k
    rw [SI.phase,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at k
    simpa only [density,part,Pi.one_apply,one_mul] using k
  rw [sample,l,Measure.map_zero]

theorem absent_entry (p : WeakSDE D y i F U)
    (v : ∀ᵐ x, (y.u i).number 0 x = 0) :
    (enlargedLaw F).map (entryState ∘ Prod.fst) = created D y i := by
  have k : F.map entryState = _ := p.entries
  rw [← Measure.map_map entry_meas measurable_fst,p.projection,k,sample_absent v,zero_add]
  rfl

theorem daughter_number {j : Fin 6} (e : Daughter (z.u 3) b P w j A κ)
    (t : ℝ) (x : Space) :
    (z.u 3).number t x = 10^20 * rawCount (w t (Spatial.back x)) j := by
  simp only [Cuts.Capped.number,Cuts.Capped.moment,PhaseMoment.mean,part,
    one_mul,PhaseMoment.cap,rawCount]
  rw [← integral_indicator measurableSet_ball,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [e.phase t x] with v h
  exact h.symm

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
