/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointEvent

/-! # Assembling the local event laws on arbitrary measurable sets -/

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

variable {P : Parameters} {u : Mild.Cell} {M L : ℝ} {b : Calibrated}
    {D W : Set Space} {y : SI.System W} {i : Fin 4} {a : ℝ → Space → Mild.Cell}

/-- Integration on a space-time region, followed by a local momentum
or draw integral. The spatial region may have a nonsmooth boundary. -/
theorem split {U : Type} [MeasurableSpace U] {ν : Measure U} [SFinite ν]
    {T : Set (ℝ × Space × U)} {f : ℝ × Space × U → ℝ≥0∞} (D : Set Space)
    (m : Measurable f) (h : MeasurableSet T) :
    (((volume.restrict (Ioc (0:ℝ) 10)).prod ((volume.restrict D).prod ν)).withDensity f) T =
      ∫⁻ t in Ioc (0:ℝ) 10, ∫⁻ x in D,
        (ν.withDensity (fun z => f (t,x,z))) ((fun z => (t,x,z)) ⁻¹' T) := by
  rw [withDensity_apply _ h,← lintegral_indicator h,lintegral_prod _ (m.indicator h).aemeasurable]
  apply lintegral_congr
  intro t
  have w : Measurable (fun z : Space × U => (t,z)) := measurable_const.prodMk measurable_id
  rw [lintegral_prod (fun z => T.indicator f (t,z)) ((m.indicator h).comp w).aemeasurable]
  apply lintegral_congr
  intro x
  have e : Measurable (fun z : U => (t,x,z)) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  rw [withDensity_apply _ (e h),← lintegral_indicator (e h)]
  rfl

/-- Integrating all local events under the actual measured phase law. -/
theorem reactions_apply (g : Operation.Cells P M L a) (h : Thermal y b P a)
    (D : Set Space) {T : Set Mark} (s : MeasurableSet T) :
    reactions D y b P a T = ∫⁻ t in Ioc (0:ℝ) 10, ∫⁻ x in D,
      localDraw b P (a t (SI.light⁻¹ • x)) ((fun z => (t,x,z)) ⁻¹' T) := by
  rw [reactions,split D (intensity_meas g b y).ennreal_ofReal s]
  simp_rw [local_eq g h]

/-- Integrating local removals under the measured SI source. -/
theorem removed_apply (D : Set Space) (y : SI.System W) (i : Fin 4)
    {T : Set State} (s : MeasurableSet T) :
    removed D y i T = ∫⁻ t in Ioc (0:ℝ) 10, ∫⁻ x in D,
      sinkSlice y i t x ((fun z => (t,x,z)) ⁻¹' T) :=
  split D (ν:=PhaseMoment.cap (y.u i).R) (f:=fun z => ENNReal.ofReal (-(signed y i z)))
    (signed_meas y i).neg.ennreal_ofReal s

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
