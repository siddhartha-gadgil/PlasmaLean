/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointCount

/-! # Simultaneous four-momentum balances on the paired histories -/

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

variable {F G : Measure Book} {R : Measure Linked}

/-- The law is carried by the physical incident and emission channels. -/
theorem accepted_draws (D : Set Space) (y : SI.System W) (b : Calibrated) (P : Parameters)
    (a : ℝ → Space → Mild.Cell) :
    ∀ᵐ z ∂reactions D y b P a, z.2.2 ∈ Local.active P.c := by
  have e : ∀ᵐ z ∂angles P, z ∈ Local.active P.c :=
    ae_restrict_mem (active_measurable P.c)
  exact ae_iff.mpr (withDensity_absolutelyContinuous _ _ (ae_iff.mp
    (Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae e))))

/-- Energy including rest mass and all three momentum components
are conserved at each accepted reaction before averaging. -/
theorem Participants.conserved (j : Participants F G (reactions D y b P a) R) :
    ∀ᵐ z ∂R,
      let d := z.1.1
      let f := exitState z.1.2.1
      let g := exitState z.2.1
      let A := read Local.alpha d
      let N := read Local.neutron d
      f.1 = d.1 ∧ g.1 = d.1 ∧ f.2.1 = d.2.1 ∧ g.2.1 = d.2.1 ∧
      A.2.2 + N.2.2 = f.2.2 + g.2.2 ∧
      Collision.H Collision.A A.2.2 + Collision.H Collision.N N.2.2 =
        Collision.H Collision.D f.2.2 + Collision.H Collision.T g.2.2 ∧
      Reaction.increment (fun i => kineticTest (masses i)) d.2.2 = Rel.Q := by
  have e := accepted_draws D y b P a
  rw [← j.events] at e
  filter_upwards [j.endpoints,ae_of_ae_map measurable_fst.fst.aemeasurable e] with z h m
  dsimp only
  rw [← h.1,← h.2]
  exact ⟨rfl,rfl,rfl,rfl,(Reaction.active_conserves m).1,(Reaction.active_conserves m).2,
    Reaction.active_release m⟩

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
