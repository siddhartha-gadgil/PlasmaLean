/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphSlice
public import PlasmaLean.Design.CircularMovingGraphPrimitiveGlue
public import PlasmaLean.Design.CircularMovingGraphClosedSides

/-! # Continuing scalar potentials to the interface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
variable {B V : Space → Space} {U : Set Space}

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (D : X →ₗ[ℝ] (Space → Space)) {L : Set Space}

open PhaseData Frequency CoilControl.SmoothBoundary

open CoilControl

open Fields.QSRank AmbientShift
open scoped ShapeCoefficient

open CoilControl.Newtonian Newtonian.Smooth

open scoped Manifold
open Metric
variable {u : Space → ℝ} {W : Space → Space}

variable (i : CurvedFace)

theorem tube_sides (oi : i.Outward (core i.R i.z)) (q : Plane) :
    ∀ᶠ p in 𝓝 ((0:ℝ),q), (i.tube p ∈ core i.R i.z ↔ p.1 < 0) ∧
      (i.tube p ∈ interior (core i.R i.z)ᶜ ↔ 0 < p.1) := by
  have clos := i.closure_core_eq oi
  obtain ⟨d,pd,h⟩ := oi
  filter_upwards [continuousAt_fst.abs.eventually
    (gt_mem_nhds (show |((0:ℝ),q).1| < d by simpa using pd))] with p hp
  rw [interior_compl]
  rcases lt_trichotomy p.1 0 with a|a|a
  · have u := (h (-p.1) ⟨neg_pos.mpr a,(by simpa [abs_of_neg a] using hp)⟩ p.2).1
    rw [neg_neg,Prod.mk.eta] at u
    exact ⟨iff_of_true u a,iff_of_false (fun h => h (subset_closure u)) (not_lt.mpr a.le)⟩
  · have m : i.tube p ∈ range i.toTestFace.map := by
      exact ⟨p.2,by simp [CurvedFace.tube,CurvedFace.ray,a]⟩
    have n : i.tube p ∈ closure (core i.R i.z) := by rw [clos]; exact .inr m
    exact ⟨iff_of_false (disjoint_right.mp i.core_off m) (not_lt.mpr a.ge),
      iff_of_false (fun h => h n) (not_lt.mpr a.le)⟩
  · have u := (h p.1 ⟨a,by simpa [abs_of_pos a] using hp⟩ p.2).2
    exact ⟨iff_of_false (mt (@subset_closure _ _ _ _) u) (not_lt.mpr a.le),iff_of_true u a⟩

def AllowsPatch (U : Set Space) (W : Space → Space) :=
  ∀ u : Space → ℝ, (∀ p ∈ interior U, HasFDerivAt u (innerSL ℝ (W p)) p) →
    ∀ x ∈ frontier (interior U), Patch (interior U) u x

theorem core_patch (oi : i.Outward (core i.R i.z)) (cw : ContDiff ℝ 1 W) :
    AllowsPatch (core i.R i.z) W := by
  intro f du x hx
  obtain ⟨q,rfl⟩ := frontier_core oi (frontier_interior_subset hx)
  have op : IsOpen (core i.R i.z) :=
    i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  apply slice_patch i _ isOpen_interior du cw
  rw [op.interior_eq]
  exact ⟨q,Iio 0,rfl,convex_Iio _,by simp [closure_Iio],(tube_sides i oi q).mono fun _ h => h.1⟩

theorem exterior_patch (oi : i.Outward (core i.R i.z)) (cw : ContDiff ℝ 1 W) :
    AllowsPatch (core i.R i.z)ᶜ W := by
  intro f du x hx
  obtain ⟨q,rfl⟩ := frontier_exterior oi (frontier_interior_subset hx)
  apply slice_patch i _ isOpen_interior du cw
  exact ⟨q,Ioi 0,rfl,convex_Ioi _,by simp [closure_Ioi],(tube_sides i oi q).mono fun _ h => h.2⟩

theorem shell_patch (o : CurvedFace) (oi : i.Outward (core i.R i.z))
    (oo : o.Outward (core o.R o.z)) (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (cw : ContDiff ℝ 1 W) : AllowsPatch (core o.R o.z \ core i.R i.z) W := by
  have op : IsOpen (core o.R o.z) :=
    o.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  intro f du x hx
  rcases frontier_shell oi oo (frontier_interior_subset hx) with ⟨q,rfl⟩ | ⟨q,rfl⟩
  · apply slice_patch i _ isOpen_interior du cw
    refine ⟨q,Ioi 0,rfl,convex_Ioi _,by simp [closure_Ioi],?_⟩
    have m : i.tube (0,q) ∈ core o.R o.z := by
      apply nest
      rw [i.closure_core_eq oi]
      exact .inr ⟨q,by simp [CurvedFace.tube,CurvedFace.ray]⟩
    filter_upwards [tube_sides i oi q,(i.tube_analytic i.normal_analytic).continuous.continuousAt.eventually
      (op.mem_nhds m)] with p h hp
    rw [Set.sdiff_eq,interior_inter,op.interior_eq,mem_inter_iff]
    exact (and_iff_right hp).trans h.2
  · apply slice_patch o _ isOpen_interior du cw
    refine ⟨q,Iio 0,rfl,convex_Iio _,by simp [closure_Iio],?_⟩
    have m : o.tube (0,q) ∈ (closure (core i.R i.z))ᶜ := by
      intro h
      exact pathComponentIn_subset (nest h) ⟨q,by simp [CurvedFace.tube,CurvedFace.ray,TestFace.map]⟩
    filter_upwards [tube_sides o oo q,(o.tube_analytic o.normal_analytic).continuous.continuousAt.eventually
      (isClosed_closure.isOpen_compl.mem_nhds m)] with p h hp
    rw [Set.sdiff_eq,interior_inter,op.interior_eq,interior_compl,mem_inter_iff]
    exact (and_iff_left hp).trans h.1

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
