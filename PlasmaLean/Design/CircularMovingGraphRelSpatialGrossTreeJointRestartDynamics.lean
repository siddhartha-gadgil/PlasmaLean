/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartOccupation

/-! # Dynamics of individual segments and exact matching at every restart -/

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

structure RealArc (D : Set Space) (y : SI.System W) (i : Fin 4) (x : Arc) : Prop where
  initial : current (start x).1 x.1 = start x
  horizon : (x.1.1 last).1 = 10
  motion : Motion y i x.1.1
  continuous : ContinuousOn (travel x.1.1) I
  inside : ∀ t ∈ I, travel x.1.1 t ∈ chamber D y i 0 10
  stamp : ∀ t ∈ Icc (start x).1 10, (travel x.1.1 t).1 = t

structure Dynamics (D : Set Space) (y : SI.System W) (i : Fin 4) (h : Run) : Prop
    extends Coherent h where
  visits : ∀ n < Join.length h, RealArc D y i (Join.entry h n)

theorem Uniformized.arc_motion (p : Uniformized D y i a F U) :
    ∀ᵐ x ∂arcs F, RealArc D y i x := by
  have h := p.sde.toProcess.histories
  have j := p.sde.toDynamics.motion
  rw [← p.sde.projection] at h j
  have e := ae_of_ae_map measurable_fst.aemeasurable (h.and j)
  have z := (p.starts.and p.ends).and e
  apply ae_restrict_of_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae z] with x q
  obtain ⟨⟨b,l⟩,⟨v,_,_,d,_,k,_,w⟩,m⟩ := q
  change (x.1.1 last).1 = 10 at l
  refine ⟨d _ ⟨b.1.le,le_rfl⟩,l,?_,v,k,?_⟩
  · exact ⟨m.ordered,m.continuous,m.velocity,m.displacement,m.absolute,m.integrable,m.power,m.work,m.endpoints⟩
  intro t r
  rw [w _ ⟨b.1.le.trans r.1,r.2⟩,min_eq_left (r.2.trans_eq l.symm),
    max_eq_right (show (x.1.1 first).1 ≤ t from r.1)]

theorem Complete.dynamics (q : Complete D y i a J F U r Q) :
    ∀ᵐ h ∂Q, Dynamics D y i h := by
  filter_upwards [q.coherent,q.joined.occurs q.excursions.arc_motion] with h c p
  exact ⟨c,p⟩

theorem Dynamics.at_knot (d : Dynamics D y i h₀) (k : n ≤ Join.length h₀) :
    phase h₀ (knot h₀ n) = Join.anchor state h₀ n := by
  rcases k.lt_or_eq with j|j
  · have l : Live h₀ (knot h₀ n) n := ⟨j,le_rfl,d.inc j⟩
    rw [d.phase_live l,← d.left j,(d.visits n j).initial]
    exact d.linked.1 n j
  rw [j,← d.end_time,phase_after le_rfl d.toCoherent,d.linked.2 _ rfl]

theorem Dynamics.read (d : Dynamics D y i h₀) (k : n < Join.length h₀)
    (p : t ∈ Icc (knot h₀ n) (knot h₀ (n+1))) :
    phase h₀ t = travel (Join.entry h₀ n).1.1 t := by
  rcases p.2.lt_or_eq with l|l
  · exact d.phase_live ⟨k,p.1,l⟩
  rw [l,d.at_knot k,← d.right k]
  rfl
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
