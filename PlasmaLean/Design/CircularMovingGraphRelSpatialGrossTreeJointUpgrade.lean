/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointConditional

/-! # Select the causal subdivision while retaining the incident and neutron laws -/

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

variable {N : Measure WithNeutron} {X Y V : Measure Book} {J : Measure Linked}
    {μ : Measure Renewal.Piece} {Q : Measure Quadruple} {m : Measure Mark}
    {U₀ U₁ : Fin 3 → I → Enlarged → ℝ}


/-- Keep the same three incident/neutron histories and the same
fast-alpha SDE, using the randomized subdivision for the alpha paths.
This choice gives the stopped conditional identities without changing
the reaction count. -/
theorem FourTracks.select {α : Fin 6 → ℝ} (s : FourTracks D y b P w α)
    (d : Regular D) (g : Operation.Cells P M L w) (h : Thermal y b P w) :
    ∃ u : FourTracks D y b P w α, u.conditional ∧
      u.joint.real univ = s.joint.real univ ∧ u.triple = s.triple ∧
      u.alphas = pieces u.aSystem b w u.aLaw := by
  have k := alpha_histories d g s.chargedEq s.fast
  obtain ⟨Q,a⟩ := join_alpha d g h s.chargedEq k s.participants s.neutronPaths
  let u : FourTracks D y b P w α :=
    { s with
      joint := Q
      alphas := pieces s.aSystem b w s.aLaw
      histories := k
      alphaPaths := a }
  exact ⟨u,u.restarted d g rfl,(a.mass s.neutronPaths).trans
    (s.alphaPaths.mass s.neutronPaths).symm,rfl,rfl⟩

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
