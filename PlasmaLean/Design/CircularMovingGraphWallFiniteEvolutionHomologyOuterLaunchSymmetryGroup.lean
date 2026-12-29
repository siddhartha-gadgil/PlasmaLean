/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchSymmetryOrder

/-! # The entire closed convex hull is invariant under the relative generator -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

namespace Symmetry

open Triple
open scoped InnerProductSpace

variable {D : Set Space} {Q R : ℝ → Space ≃ₜ Space}
    {x y w n c : Space} {t s : ℝ} {A : Space →L[ℝ] Space} {V : Space → Space}


def body (D : Set Space) := closure (convexHull ℝ D)

theorem compact_body (k : IsCompact D) : IsCompact (body D) :=
  (isBounded_convexHull.mpr k.isBounded).isCompact_closure

theorem mem_body (k : IsCompact D) (i : D.Nonempty)
    (A : Space →L[ℝ] Space) (c : Space) (x : Space) :
    x ∈ body D ↔ ∀ n, ⟪n,x⟫ ≤ altitude D (spin A c) n 0 := by
  have e : ⇑(spin A c 0) = id := funext (spin_zero A c)
  simpa only [e,image_id,body] using mem_hull k i (spin A c) 0 x

theorem projection_body (k : IsCompact D) (i : D.Nonempty)
    (A : Space →L[ℝ] Space) (c n : Space) (t : ℝ)
    (hx : x ∈ body D) : ⟪n,spin A c t x⟫ ≤ altitude D (spin A c) n t := by
  let m := (turn A t).adjoint n
  have l := (mem_body k i A c x).mp hx m
  obtain ⟨y,hy,j⟩ := altitude_max k i (spin A c) m 0
  have z : spin A c 0 y = y := spin_zero A c y
  rw [j,z] at l
  refine le_trans ?_ (le_altitude k hy (spin A c) n t)
  rw [spin_projection,spin_projection A c n y]
  exact add_le_add_left l _

/-- The residual angular generator belongs to the exact continuous
symmetry group of the hull. This conclusion uses the single-contact
inequality in each support direction, even at a flat face. -/
def Preserves (D : Set Space) (A : Space →L[ℝ] Space) (c : Space) :=
  ∀ t, spin A c t '' body D = body D

theorem Outgoing.preserves (b : Outgoing D (fun x => A (x-c)))
    (k : IsCompact D) (s : Skew A) : Preserves D A c := by
  obtain ⟨x,hx,_⟩ := b 0
  have i : D.Nonempty := ⟨x,hx.1⟩
  have e (t : ℝ) (ht : t ≤ 0) : spin A c t '' body D = body D := by
    apply isometric_onto (compact_body k) (s.isometry c t)
    intro y hy
    apply (mem_body k i A c _).mpr
    intro n
    exact (projection_body k i A c n t hy).trans (b.level k n ht)
  intro t
  rcases le_total t 0 with j|j
  · exact e t j
  have r := congrArg (fun U : Set Space => spin A c t '' U) (e (-t) (neg_nonpos.mpr j))
  have y : (fun x => spin A c t (spin A c (-t) x)) = id := by
    funext w
    change spinMap A c t (spinMap A c (-t) w) = w
    rw [spin_add,add_neg_cancel,spin_zero]
  simpa only [image_image,y,image_id] using r.symm

/-- For a skew generator the infinitesimal outward condition already
rules out unbounded screws after subtraction of the observed common
velocity. -/
theorem Outgoing.symmetry {b : Space}
    (r : Outgoing D (fun x => A x + b)) (k : IsCompact D) (s : Skew A) :
    ∃ c, A c = -b ∧ Preserves D A c := by
  obtain ⟨c,h⟩ := r.centre
  refine ⟨c,h,Outgoing.preserves ?_ k s⟩
  simpa only [map_sub,h,sub_neg_eq_add] using r

end Symmetry

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
