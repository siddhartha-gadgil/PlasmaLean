/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointNeutralPrior

/-! # Successive conditional laws at neutron and charged-daughter launch -/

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


set_option synthInstance.maxSize 256

variable (s : FourTracks D y b P w α)


/-- First reveal both incident paths and the reaction. Next follow the
neutron with a conditional weak SDE. Finally the charged daughter may
be followed even given this entire neutron trajectory. -/
theorem FourTracks.outgoing (d : Regular D) (c : s.conditional)
    (v : ∀ᵐ x, (s.nSystem.u 3).number 0 x = 0) :
    ∃ u : FourTracks D y b P w α, u.conditional ∧
      Tags.Conditional u.nSystem 3 u.nDriver (u.triple.map Prod.swap) ∧
      Launch.Law u.aSystem 3 u.aDriver u.joint ∧
      u.incoming = s.incoming ∧ u.joint.map Prod.snd = s.joint.map Prod.snd ∧
      u.joint.real univ = s.joint.real univ := by
  obtain ⟨N,n,l⟩ := s.neutron_prior d v
  have := s.alphaPaths.finite
  have := n.finite
  have : StandardBorelSpace Book := inferInstance
  have : StandardBorelSpace Stochastic.WienerTriple := inferInstance
  have : StandardBorelSpace Enlarged := inferInstance
  have : StandardBorelSpace Mark := inferInstance
  have : StandardBorelSpace Linked := inferInstance
  have : StandardBorelSpace WithNeutron := inferInstance
  have : Nonempty Book := inferInstance
  have : Nonempty Stochastic.WienerTriple := inferInstance
  have : Nonempty Enlarged := inferInstance
  have : Nonempty Draw := by
    obtain ⟨x,_⟩ := (ae_of_all (trials (by norm_num : (15:ℝ) ∈ Icc 15 15.01)) fun _ => True.intro).exists
    exact ⟨x⟩
  have : Nonempty Mark := inferInstance
  have : Nonempty Linked := inferInstance
  have : Nonempty WithNeutron := inferInstance

  have j : (s.joint.map Prod.snd).map Renewal.launch = N.map (read Local.alpha ∘ markOf) := by
    rw [s.launch_counts,← Measure.map_map (read_meas Reaction.outlet_alpha) markOf_meas,
      ← Measure.map_map (read_meas Reaction.outlet_alpha) markOf_meas,
      n.events s.participants,s.neutronPaths.events s.participants]
  obtain ⟨K,k,f,p,q,h⟩ := Launch.match_prior
    ((read_meas Reaction.outlet_alpha).comp markOf_meas) j
  let Q := Launch.roll (s.joint.map Prod.snd) K
  have a : JoinedAlpha N s.alphas Q := ⟨f,p,q.trans s.alphaPaths.paths,h⟩
  let u : FourTracks D y b P w α :=
    { s with triple := N, neutronPaths := n, joint := Q, alphaPaths := a }
  have t : u.conditional := by
    refine ⟨c.1,?_⟩
    change Restarted s.aSystem 3 s.aDriver ((Launch.roll (s.joint.map Prod.snd) K).map Prod.snd)
    rw [q]
    exact c.2
  exact ⟨u,t,l,Launch.conditional s.fast c.2,rfl,q,
    (a.mass n).trans (s.alphaPaths.mass s.neutronPaths).symm⟩
end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
