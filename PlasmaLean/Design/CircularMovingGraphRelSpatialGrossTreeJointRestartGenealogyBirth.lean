/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyMarked

/-! # Co-location and eventwise conservation on the new history space -/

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


namespace Restart

variable {a₁ a₂ : ℝ → ℝ} {h : Space → ℝ} {c : Cuts.Capped W}


open Stochastic

variable {t : ℝ} {B : Set Enlarged} {f : State → ℝ≥0∞}


open Gross
set_option synthInstance.maxSize 256


variable {K : Choice} {Q : Measure Run} {J : Measure State} {r : Arc}

variable {G : Kernel State Run} [IsMarkovKernel G] {μ : Measure Arc} {E : Set Visit}

variable {s v u₀ : ℝ} {T : Set Run} {h₀ : Run} {n m : ℕ}

variable {j k : I} {u₁ : Transition.Jet State} {X : ℝ → Book → ℝ}

variable {g : State → ℝ} {H : Measure Run}

namespace Genealogy

variable {Y : Type} [mY : MeasurableSpace Y] {G₀ : Kernel State Y} [IsMarkovKernel G₀]
    {μ₀ : Measure Book} {M₀ : I → Book → ℝ} {g₀ : Book × Y → ℝ}


variable {σ : FourTracks D y b P w α}


def deuterium (z : WithNeutron) : Book := z.1.1.2.1
def tritium (z : WithNeutron) : Book := z.1.2.1
def neutron (z : WithNeutron) : Book := z.2.1

def CollisionData (z : WithNeutron) :=
  let x := markOf z
  0 < x.1 ∧ x.1 < 10 ∧
  (entryState (deuterium z)).1 < x.1 ∧ (exitState (deuterium z)).1 = x.1 ∧
  (entryState (tritium z)).1 < x.1 ∧ (exitState (tritium z)).1 = x.1 ∧
  (entryState (neutron z)).1 = x.1 ∧ (exitState (neutron z)).1 = 10 ∧
  travel (deuterium z) x.1 = phaseD x ∧ travel (tritium z) x.1 = phaseT x ∧
  unscale (travel (neutron z) x.1) = read Rel.Kernel.Local.neutron x

def Conserves (z : WithNeutron) (x : State) :=
  let f := exitState (deuterium z)
  let g := exitState (tritium z)
  let n := unscale (entryState (neutron z))
  x.2.2 + n.2.2 = f.2.2 + g.2.2 ∧
  Collision.H Collision.A x.2.2 + Collision.H Collision.N n.2.2 =
    Collision.H Collision.D f.2.2 + Collision.H Collision.T g.2.2 ∧
  Reaction.increment (fun i => kineticTest (masses i)) (markOf z).2.2 = Rel.Q

theorem collision (σ : FourTracks D y b P w α) (d : Regular D) :
    ∀ᵐ z ∂σ.triple, CollisionData z ∧ Conserves z (alphaBirth z) := by
  have := σ.alphaPaths.finite
  have : StandardBorelSpace Book := inferInstance
  have : StandardBorelSpace Stochastic.WienerTriple := inferInstance
  have : StandardBorelSpace Enlarged := inferInstance
  have : StandardBorelSpace Mark := inferInstance
  have : StandardBorelSpace Linked := inferInstance
  have : StandardBorelSpace WithNeutron := inferInstance
  have : StandardBorelSpace Renewal.Piece := inferInstance
  have : StandardBorelSpace Quadruple := inferInstance
  have : Nonempty Draw := by
    obtain ⟨x,_⟩ := (ae_of_all (trials (by norm_num : (15:ℝ) ∈ Icc 15 15.01)) fun _ => True.intro).exists
    exact ⟨x⟩
  have : Nonempty WithNeutron := inferInstance
  have : Nonempty Renewal.Piece := inferInstance
  have : Nonempty Quadruple := inferInstance
  rw [← σ.alphaPaths.previous]
  filter_upwards [graph_lift measurable_fst ((σ.realized d).2.and σ.alphaPaths.contact)]
    with z v
  obtain ⟨x,rfl,⟨m,c⟩,e⟩ := v
  obtain ⟨b,t,d,f,g,h,n,r,_,_,_,p,q,l,_⟩ := m
  refine ⟨⟨b,t,d,f,g,h,n,r,p,q,l⟩,?_⟩
  rw [alphaBirth,e]
  exact c

def Flight (z : Book) :=
  0 < (z first).1 ∧ (z first).1 < (z last).1 ∧ (z last).1 ≤ 10 ∧
    travel z (z first).1 = z first ∧ travel z (z last).1 = z last

theorem projected_flight (q : Begun σ F U r Q) :
    ∀ᵐ z ∂Q.map project, Flight z := by
  filter_upwards [q.projected] with z e
  obtain ⟨h,rfl,d⟩ := e
  rw [Flight,d.project_first,d.project_last]
  have m := d.interval
  refine ⟨m.1,m.2.1,m.2.2,?_,?_⟩
  · exact (d.project_travel ⟨m.1.le,m.2.1.le.trans m.2.2⟩).trans (d.phase_before le_rfl)
  exact (d.project_travel ⟨m.1.le.trans m.2.1.le,m.2.2⟩).trans (phase_after le_rfl d.toCoherent)

end Genealogy
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
