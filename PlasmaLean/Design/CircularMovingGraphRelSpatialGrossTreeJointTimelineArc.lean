/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointTimelinePrimitive

/-! # The physical observables on either side of the momentum reset -/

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


variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x l u : ℝ} {A B : ℝ → G} {h : Book}

/-- Read the actual fast trajectory through the conversion instant,
then read the thermal one. -/
def activeOn (φ : Book → ℝ → G) : Outcome → ℝ → G :=
  Sum.elim (fun z => φ z.2.1.1)
    (fun z => splitAt z.2.1.2.2.2 (φ z.2.1.2.1.1) (φ z.1.1))

def birth (z : Outcome) := (prior z).2.2.1

def position := activeOn particlePosition

def velocity := activeOn (particleVelocity 3)

def kinetic := activeOn (particleEnergy 3)

def power (y : SI.System W) := activeOn (electricPower y 3)

/-- Cumulative loss of particle kinetic energy in joules. The event
is counted exactly once, from strictly after the fast endpoint. -/
def loss : Outcome → ℝ → ℝ := Sum.elim (fun _ _ => 0) fun z =>
  let t := z.2.1.2.2.2
  splitAt t (fun _ => 0) (fun _ =>
    particleEnergy 3 z.2.1.2.1.1 t - particleEnergy 3 z.1.1 t)

theorem Balance.shift (b : Balance A B l u) (c : G) :
    Balance (fun t => A t + c) B l u :=
  ⟨b.integrable,fun _ _ h e k => (add_sub_add_right_eq_sub ..).trans (b.increment _ _ h e k)⟩

theorem displacement (p : Motion y 3 h) (a : (h first).1 ≤ l) (b : u ≤ (h last).1) :
    Balance (particlePosition h) (particleVelocity 3 h) l u := by
  refine ⟨?_,fun _ _ i j k => p.displacement _ _ (a.trans i) j (k.trans b)⟩
  exact (p.continuous.mono (Icc_subset_Icc a b)).integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem work (p : Motion y 3 h) (a : (h first).1 ≤ l) (b : u ≤ (h last).1) :
    Balance (particleEnergy 3 h) (electricPower y 3 h) l u :=
  ⟨p.integrable.mono_set (Ioc_subset_Ioc a b),
    fun _ _ i j k => p.work _ _ (a.trans i) j (k.trans b)⟩

theorem work_same (s : FourTracks D y b P w α)
    (p : Motion s.aSystem 3 h) (a : (h first).1 ≤ l) (b : u ≤ (h last).1) :
    Balance (particleEnergy 3 h) (electricPower y 3 h) l u := by
  have t : electricPower s.aSystem 3 h = electricPower y 3 h := by
    funext z
    rw [electricPower,electricPower,s.fields.1]
  rw [← t]
  exact work p a b

end Timeline

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
