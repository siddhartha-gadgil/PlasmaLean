/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingSlice

/-! # Exact conditional moment coupling for the measured SI phase variables -/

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

namespace Kinetic

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}

/-- Splitting the signed source into physical phase births and removals
gives the forward identity for a single time-space-momentum tensor. -/
theorem balanced (d : Regular D) (p : KineticBalance D y i R)
    (a : ContDiff ℝ ∞ α) (f : ContDiff ℝ ∞ φ) (g : ContDiff ℝ ∞ ψ)
    (j : r ∈ I) (k : s ∈ I) (l : r ≤ s) :
    Transition.Balanced (incoming D y i r s) (outgoing D y i r s)
      (occupied D y i r s) (tensor y i α φ ψ) := by
  have := incoming_finite d y i r s
  have := outgoing_finite d y i r s
  have c := tensor_cont y i a f g
  have m := compact_int (compact d y i r s) (incoming_inside d y i l) c
  have n := compact_int (compact d y i r s) (outgoing_inside d y i l) c
  have h := tensor_int d y i a f g r s
  refine ⟨c,tensor_meas y i a f g,m,n,h,?_⟩
  obtain ⟨m₁,m₂⟩ := integrable_add_measure.mp m
  obtain ⟨n₁,n₂⟩ := integrable_add_measure.mp n
  obtain ⟨w,z⟩ := signed_identity (signed_meas y i) m₂ n₂
  obtain ⟨u,v⟩ := occupied_identity d y i r s (tensor y i α φ ψ).2.1
  have q := change_integral d p a f g j k l w
  rw [integral_add (u.mp h) w] at q
  rw [incoming,outgoing,integral_add_measure m₁ m₂,integral_add_measure n₁ n₂,v]
  linarith only [q,z]

/-- The measured weak equation extends to every finite linear combination
of smooth tensor tests on the same space-time chamber. -/
theorem forward (d : Regular D) (p : KineticBalance D y i R)
    (j : r ∈ I) (k : s ∈ I) (l : r ≤ s) :
    Transition.Forward (tests y i) (incoming D y i r s) (outgoing D y i r s)
      (occupied D y i r s) := by
  apply Transition.forward_span
  rintro _ ⟨α,φ,ψ,a,f,g,rfl⟩
  exact balanced d p a f g j k l

/-- Simultaneous conditional moment identities on a measured SI slab.
The first coupling joins phase starts to ends. The second joins starts
to occupations and retains the complete measured space-time marginal. -/
theorem slab (d : Regular D) (p : KineticBalance D y i R)
    (b : ∀ v : Space, 0 ≤ y.ν i ‖v‖) (j : r ∈ I) (k : s ∈ I) (l : r ≤ s) :
    ∃ P Q, Transition.Slab (tests y i) (incoming D y i r s) (outgoing D y i r s)
      (occupied D y i r s) P Q := by
  have := incoming_finite d y i r s
  have := outgoing_finite d y i r s
  have := occupied_finite d y i r s
  refine (forward d p j k l).supported (closed y i)
    ((compact d y i r s).insert (r,0,0)) (insert_nonempty _ _) (fun z _ => b z.2.2) ?_ ?_ ?_
  · exact (incoming_inside d y i l).mono (fun _ h => mem_insert_of_mem _ h)
  · exact (outgoing_inside d y i l).mono (fun _ h => mem_insert_of_mem _ h)
  exact (occupied_inside d y i r s).mono (fun _ h => mem_insert_of_mem _ h)

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
