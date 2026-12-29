/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointTimelineDrift

/-! # A single conditional law on the joined histories -/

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
set_option synthInstance.maxSize 512


open Stochastic

namespace Timeline

variable {s : FourTracks D y b P w α} {q : Helium s} {t v : I} {j : Fin 3}


variable {E : Set Outcome} {f g : Outcome → ℝ}


/-- Conditional identities for one combined population in a single
filtration. The generation and conversion outcomes have not been
conditioned upon at the time of launch. -/
structure Switched (q : Helium s) : Prop where
  test : ∀ A ∈ Kinetic.tests s.aSystem 3, ∀ B ∈ Kinetic.tests y 3,
    ∀ t v : I, t ≤ v → ∀ E, Observed t E → Centered q E (tested A B t v)
  noise : ∀ t v : I, t ≤ v → ∀ E, Observed t E → ∀ j, Centered q E (noiseStep s j t v)
  momentum : ∀ t v : I, t ≤ v → ∀ E, Observed t E → ∀ j,
    ∀ᵐ z ∂(law q).restrict E, Timeline.momentum v z j - Timeline.momentum t z j =
      drift s j t v z + jump (fun x => x j) t v z + noiseStep s j t v z
  centered : ∀ t v : I, t ≤ v → ∀ E, Observed t E → ∀ j,
    Centered q E (fun z => Timeline.momentum v z j - Timeline.momentum t z j -
      drift s j t v z - meanJump (fun x => x j) 0 t v z)
  energy : ∀ t v : I, t ≤ v → ∀ E, Observed t E →
    Centered q E (fun z => jump (shellK Collision.A) t v z -
      meanJump (shellK Collision.A) 22.5 t v z)

theorem switched (q : Helium s) (p : Launch.Law s.aSystem 3 s.aDriver s.joint) :
    Switched q :=
  ⟨fun _ h _ b _ _ e _ a => tests p h b e a,
    fun _ _ e _ a => noise_centered p e a,fun _ _ e _ a => equation q e a,
    fun _ _ e _ a => momentum_centered p e a,fun _ v _ _ a => jump_energy a v⟩

theorem mass (q : Helium s) : (law q).real univ = s.joint.real univ := by
  have h := congrArg (fun ν : Measure Quadruple => ν univ) (forget q).map_eq
  simp only [Measure.map_apply prior_meas MeasurableSet.univ,preimage_univ] at h
  exact congrArg ENNReal.toReal h

end Timeline

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
