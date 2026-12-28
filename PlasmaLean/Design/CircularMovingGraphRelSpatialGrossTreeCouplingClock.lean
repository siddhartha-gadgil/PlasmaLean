/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingIndexed

/-! # Expected occupied time from a conditional endpoint distribution -/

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

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {K L : Kernel State State}

/-- The region between the given starting time and an endpoint time. -/
def lifespan (t : ℝ) : Set (State × ℝ) := {z | z.2 ∈ Ioc t z.1.1}

/-- With a fixed start time, average the elapsed Lebesgue intervals over
the terminal kernel. The outer window makes the definition finite even
away from physically relevant starts. -/
def elapsed (r s t : ℝ) (μ : Measure State) : Measure ℝ :=
  ((μ.prod (volume.restrict (Ioc r s))).restrict (lifespan t)).map Prod.snd

/-- The interval relation is Borel. -/
theorem lifespan_meas (t : ℝ) : MeasurableSet (lifespan t) := by
  change MeasurableSet ({z : State × ℝ | t < z.2} ∩ {z | z.2 ≤ z.1.1})
  exact (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))

/-- The bounded time interval prevents an infinite occupancy mass. -/
instance elapsed_finite (r s t : ℝ) (μ : Measure State) [IsFiniteMeasure μ] :
    IsFiniteMeasure (elapsed r s t μ) := by
  unfold elapsed
  infer_instance

/-- Average elapsed time is carried by the recorded window. -/
theorem elapsed_inside (r s t : ℝ) (μ : Measure State) :
    ∀ᵐ u ∂elapsed r s t μ, u ∈ Icc r s := by
  apply (ae_map_iff measurable_snd.aemeasurable measurableSet_Icc).mpr
  apply ae_restrict_of_ae
  apply (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Icc)).mpr
  filter_upwards with x
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z h
  exact Ioc_subset_Icc_self h

/-- Every deterministic elapsed-time test can be evaluated by first
integrating it along the interval to the sampled endpoint. -/
theorem elapsed_integral {μ : Measure State} [IsFiniteMeasure μ] (j : r ≤ t)
    (k : ∀ᵐ z ∂μ, z.1 ≤ s) {f : ℝ → ℝ} (c : Continuous f) :
    (∫ u, f u ∂elapsed r s t μ) = ∫ z, (∫ u in Ioc t z.1, f u) ∂μ := by
  have v : IntegrableOn f (Ioc r s) :=
    (c.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have a := (v.comp_snd μ).indicator (lifespan_meas t)
  rw [elapsed,integral_map measurable_snd.aemeasurable c.aestronglyMeasurable,
    ← integral_indicator (lifespan_meas t),integral_prod _ a]
  apply integral_congr_ae
  filter_upwards [k] with z h
  have b : (fun u => (lifespan t).indicator (fun x => f x.2) (z,u)) =
      (Ioc t z.1).indicator f := by
    funext u
    by_cases m : u ∈ Ioc t z.1
    · rw [indicator_of_mem (show (z,u) ∈ lifespan t from m),indicator_of_mem m]
    rw [indicator_of_notMem (show (z,u) ∉ lifespan t from m),indicator_of_notMem m]
  rw [b,setIntegral_indicator measurableSet_Ioc,inter_eq_self_of_subset_right (Ioc_subset_Ioc j h)]

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
