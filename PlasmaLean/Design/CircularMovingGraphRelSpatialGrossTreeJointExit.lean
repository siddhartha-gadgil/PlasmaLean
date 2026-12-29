/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointPair

/-! # Recovering the reaction endpoint law before terminal censoring -/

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

variable {D W : Set Space} {y : SI.System W} {i : Fin 4} {P : Measure Book}

/-- Final recorded time, position and momentum, including the terminal
sample for survivors. -/
def exitState (z : Book) : State := z last

theorem exit_meas : Measurable exitState := measurable_pi_apply _

/-- Histories whose final stamp precedes the end of the pulse. -/
def lost (P : Measure Book) := P.restrict {z | (exitState z).1 < 10}

/-- Continuous spacetime removal before the terminal time carries no atom
at the final observation. -/
theorem before_end (d : Regular D) (y : SI.System W) (i : Fin 4) :
    ∀ᵐ z ∂weight (box D y i 0 10) (-signed y i), z.1 < 10 := by
  have := phase_finite d y i
  have e : ∀ᵐ t : ℝ ∂volume, t ≠ 10 := by
    rw [ae_iff]
    simp
  have k : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10), t < 10 := by
    filter_upwards [ae_restrict_of_ae e,ae_restrict_mem measurableSet_Ioc] with t n a
    exact lt_of_le_of_ne a.2 n
  have a : ∀ᵐ z ∂box D y i 0 10, z.1 < 10 := Measure.quasiMeasurePreserving_fst.ae k
  exact ae_iff.mpr (withDensity_absolutelyContinuous _ _ (ae_iff.mp a))

/-- The exact phase-space removal law, with all survivors removed. -/
theorem lost_exit (d : Regular D) (p : Process D y i P) :
    (lost P).map exitState = weight (box D y i 0 10) (-signed y i) := by
  let E := {z : State | z.1 < 10}
  have m : MeasurableSet E := measurableSet_lt measurable_fst measurable_const
  have s : (sample D y i 10).restrict E = 0 := by
    rw [Measure.restrict_eq_zero,sample,Measure.map_apply
      (f:=Prod.mk (10:ℝ)) (measurable_const.prodMk measurable_id) m]
    simp [E,preimage]
  change (P.restrict (exitState ⁻¹' E)).map exitState = _
  have h : P.map exitState = _ := p.removals
  rw [← Measure.restrict_map exit_meas m,h,Measure.restrict_add,s,zero_add]
  exact Measure.restrict_eq_self_of_ae_mem (before_end d y i)

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
