/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointOutlet

/-! # The pure reaction parts of the four recorded source channels -/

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

/-- Removal of fast helium by thermalization is separate from its birth.
The signed source plus this removal reconstructs the gross birth law. -/
def slowdown (b : Calibrated) (u : Mild.Cell) (x : Space) :=
  rawGate b u * (3 * (Window.alphaGate x * u (4,x)))

/-- D and T are removed at this mark, a fast helium nucleus and a neutron
are born there. The slot 4 source must first be corrected for thermalization. -/
theorem slots (h : Planar.Kinetic.Packed P M L u) (b : Calibrated) :
    ∀ᵐ x : Space ∂volume,
      -(10^20 * rawLaw b P u (0,x)) = strength b u * Reaction.density P takeD u x ∧
      -(10^20 * rawLaw b P u (1,x)) = strength b u * Reaction.density P takeT u x ∧
      10^20 * (rawLaw b P u (4,x) + slowdown b u x) =
        strength b u * Reaction.density P Local.alpha u x ∧
      10^20 * rawLaw b P u (5,x) = strength b u * Reaction.density P Local.neutron u x := by
  have a := (Mild.physical_fuels P h.fuel le_rfl).net
  filter_upwards [Reaction.species_ae a 0,Reaction.species_ae a 1,
    Reaction.species_ae a 4,Reaction.species_ae a 5] with x d t j k
  obtain ⟨l,m,_,_,n,o⟩ := Reaction.net_slots P u x
  unfold rawLaw slowdown strength
  rw [← d,← t,← j,← k,l,m,n,o]
  norm_num [Reaction.place]
  ring_nf
  trivial

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
