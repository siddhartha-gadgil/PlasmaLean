/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointGate

/-! # Gated D–T events in laboratory spacetime -/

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

/-- Retain the active incident pairs and the isotropic emission angle. -/
abbrev angles (P : Parameters) := draws.restrict (Local.active P.c)

/-- A common measure on all collision coordinates in laboratory spacetime. -/
def reactions (D : Set Space) (y : SI.System W) (b : Calibrated) (P : Parameters)
    (a : ℝ → Space → Mild.Cell) : Measure Mark :=
  ((volume.restrict (Ioc (0:ℝ) 10)).prod ((volume.restrict D).prod (angles P))).withDensity
    (fun z => ENNReal.ofReal (intensity y b P a z))

/-- The measured SI representatives lead to exactly the physical draw
law at every space-time point. -/
theorem local_eq (g : Operation.Cells P M L a) (h : Thermal y b P a) (t : ℝ) (x : Space) :
    (angles P).withDensity (fun z => ENNReal.ofReal (intensity y b P a (t,x,z))) =
      localDraw b P (a t (SI.light⁻¹ • x)) := by
  have d : Reaction.feed P (a t (SI.light⁻¹ • x)) 0 =ᵐ[Reaction.cap]
      fun p => incident y 0 (t,x,p) := incident_ae h g 0 (Or.inl rfl) t x
  have e : Reaction.feed P (a t (SI.light⁻¹ • x)) 1 =ᵐ[Reaction.cap]
      fun p => incident y 1 (t,x,p) := incident_ae h g 1 (Or.inr rfl) t x
  apply withDensity_congr_ae
  refine ae_restrict_of_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (Measure.quasiMeasurePreserving_fst.ae d),
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae e)] with z l m
  change ENNReal.ofReal (_ * (_ * (_ * _))) =
    ENNReal.ofReal (strength b (a t (SI.light⁻¹ • x)) *
      (scaledRate P.c P.q z.1 * (Reaction.feed P (a t (SI.light⁻¹ • x)) 0 z.1.1 *
        Reaction.feed P (a t (SI.light⁻¹ • x)) 1 z.1.2)))
  rw [l,m]

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
