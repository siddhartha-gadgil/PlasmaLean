/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditFarCharge

/-! # Cubic decay for every finite-energy harmonic side with zero total flux -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical Topology

open PlasmaLean.Circular.Construction.Flow.Persist
open Stress Fields.QSRank SmoothBoundary
open InnerProductSpace Module
open scoped Laplacian
namespace FarAudit
theorem axis_inside (s : CurvedFace) (out : s.Outward (core s.R s.z)) :
    circle 0 ∈ core s.R s.z := by
  have m : s.toTestFace.map 0 ∈ closure (core s.R s.z) := by
    rw [s.closure_core_eq out]
    exact Or.inr (mem_range_self _)
  have n : (core s.R s.z).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h,closure_empty] at m
    exact m
  obtain ⟨x,h⟩ := n
  exact JoinedIn.refl (JoinedIn.source_mem h)

/-- A single enclosing surface suffices. Its placement is independent of the
actual sheet regularity and of the support of any external current. -/
theorem far {A : Set Space} (op : IsOpen A)
    (a : HarmonicSide Aᶜ) (ma : MemLp a.Y 2 (volume.restrict Aᶜ))
    (zero : (∫ x in A, fieldDiv a.Y x) = 0)
    (s : CurvedFace) (out : s.Outward (core s.R s.z))
    (cp : IsCompact (closure (core s.R s.z))) (sub : A ⊆ core s.R s.z) :
    Decay a.u a.Y := by
  have os : IsOpen (core s.R s.z) :=
    s.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have q := axis_inside s out
  have inc := compl_subset_compl.mpr sub
  let b : HarmonicSide (core s.R s.z)ᶜ :=
    ⟨a.u,a.Y,a.cu,a.cy,a.decay,fun x h => a.grad x (inc h),fun x h => a.harm x (inc h)⟩
  have rep := Newtonian.represents s out q cp b (ma.mono_measure (Measure.restrict_mono inc le_rfl))
  have fluxZero : (∫ z, flux s b.Y z ∂cellMeasure) = 0 := by
    have g := core_gauss s out q cp a.cy
    rw [charge_cut op os sub a,zero] at g
    exact neg_eq_zero.mp g.symm
  obtain ⟨R,pR,h⟩ := cp.isBounded.subset_ball_lt 0 0
  have tr (z) : ‖s.toTestFace.map z‖ ≤ R := by
    have m : s.toTestFace.map z ∈ closure (core s.R s.z) := by
      rw [s.closure_core_eq out]
      exact Or.inr (mem_range_self _)
    simpa only [mem_ball,dist_zero_right] using (show dist _ _ ≤ R from le_of_lt (h m))
  let C := (∫ z, bound s b R z ∂cellMeasure) / Newtonian.mass
  apply upgrade a (show 0 < 2*R by positivity) (show 0 < |C|+1 by positivity)
  intro y hy
  have n : y ∉ closure (core s.R s.z) := by
    intro m
    have g : ‖y‖ < R := by simpa only [mem_ball,dist_zero_right] using h m
    linarith
  exact ⟨fun m => n (subset_closure (sub m)),(potential_bound s b tr rep fluxZero hy n).trans
    ((le_abs_self C).trans (le_add_of_nonneg_right one_pos.le))⟩
end FarAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
