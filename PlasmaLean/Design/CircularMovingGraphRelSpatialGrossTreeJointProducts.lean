/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointProject

/-! # The same reactions give the recorded product populations -/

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

/-- Each measurable product test is a marginal of the spacetime
event measure. Slowdown does not count as a negative birth. -/
theorem product_maps (g : Operation.Cells P M L a) (h : Thermal y b P a) (D : Set Space)
    {T : Set State} (s : MeasurableSet T) :
    (reactions D y b P a).map (read Local.alpha) T =
      (∫⁻ t in Ioc (0:ℝ) 10, ∫⁻ x in D,
        birthA b P (a t (SI.light⁻¹ • x)) ((fun z => (t,x,z)) ⁻¹' T)) ∧
    (reactions D y b P a).map (read Local.neutron) T =
      ∫⁻ t in Ioc (0:ℝ) 10, ∫⁻ x in D,
        birthN b P (a t (SI.light⁻¹ • x)) ((fun z => (t,x,z)) ⁻¹' T) := by
  rw [projected Reaction.outlet_alpha g h D s,projected Reaction.outlet_neutron g h D s]
  simp_rw [fun t x => (local_products (g.packed t (SI.light⁻¹ • x)) b).1,
    fun t x => (local_products (g.packed t (SI.light⁻¹ • x)) b).2]
  simp

/-- The endpoint gluing hypotheses hold for every actual SI reaction
law with a matched thermal system. -/
theorem realize (d : Regular D) (g : Operation.Cells P M L a) (h : Thermal y b P a)
    {F G : Measure Book} {U V : Fin 3 → I → Enlarged → ℝ}
    (p : WeakSDE D y 0 F U) (q : WeakSDE D y 1 G V) :
    ∃ R, Participants F G (reactions D y b P a) R := by
  obtain ⟨l,r⟩ := fuel_maps g h D
  exact attach d p q l r

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
