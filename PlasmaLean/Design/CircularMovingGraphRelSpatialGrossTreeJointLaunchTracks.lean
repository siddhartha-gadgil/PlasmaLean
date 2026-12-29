/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointLaunchGlue

/-! # Choosing a launch coupling preserving both populations -/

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


-- A conversion mark groups four histories with their Wiener drivers.
set_option synthInstance.maxSize 256


variable (s : FourTracks D y b P w α)


theorem FourTracks.launch_counts :
    (s.joint.map Prod.snd).map Renewal.launch =
      s.triple.map (read Local.alpha ∘ markOf) := by
  have h := (read_meas Reaction.outlet_alpha).comp markOf_meas
  rw [← s.alphaPaths.previous,Measure.map_map launch_meas measurable_snd,
    Measure.map_map h measurable_fst]
  exact (Measure.map_congr s.alphaPaths.contact).symm

/-- Choose a coupling with all three other tracks available when the
fast alpha is observed. The full triple and the entire alpha marginal
remain unchanged. -/
theorem FourTracks.rejoin (c : s.conditional) :
    ∃ u : FourTracks D y b P w α, u.conditional ∧
      Launch.Law u.aSystem 3 u.aDriver u.joint ∧
      u.triple = s.triple ∧ u.joint.map Prod.snd = s.joint.map Prod.snd ∧
      u.joint.real univ = s.joint.real univ := by
  have := s.alphaPaths.finite
  have := s.neutronPaths.finite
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

  obtain ⟨K,k,f,p,q,j⟩ := Launch.match_prior
    ((read_meas Reaction.outlet_alpha).comp markOf_meas) s.launch_counts
  let Q := Launch.roll (s.joint.map Prod.snd) K
  have a : JoinedAlpha s.triple s.alphas Q := ⟨f,p,q.trans s.alphaPaths.paths,j⟩
  let u : FourTracks D y b P w α := { s with joint := Q, alphaPaths := a }
  have t : u.conditional := by
    refine ⟨c.1,?_⟩
    change Restarted s.aSystem 3 s.aDriver ((Launch.roll (s.joint.map Prod.snd) K).map Prod.snd)
    rw [q]
    exact c.2
  exact ⟨u,t,Launch.conditional s.fast c.2,rfl,q,
    (a.mass s.neutronPaths).trans (s.alphaPaths.mass s.neutronPaths).symm⟩

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
