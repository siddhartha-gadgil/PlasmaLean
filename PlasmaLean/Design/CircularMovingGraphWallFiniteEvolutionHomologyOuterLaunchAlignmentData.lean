/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchPoseBoundary

/-! # Exact alignment to the compact hull symmetry group -/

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

namespace Pose

open Triple Symmetry

variable {D : Set Space} {Q : ℝ → Space ≃ₜ Space}
    {x y w n : Space} {t s ε : ℝ} {P B : Frame}
    {C : ℕ → Frame} {r : ℕ → ℝ}
variable {S : ℕ → Frame} {A : Space →L[ℝ] Space} {c : Space}


theorem act_body (h : Isometry (act P)) (D : Set Space) :
    act P '' body D = body (act P '' D) := by
  let f : Space →ᵃ[ℝ] Space := ⟨act P,P.1.toLinearMap,fun x y => by
    change P.1 (y+x) + P.2 = P.1 y + (P.1 x + P.2)
    rw [map_add,add_assoc]⟩
  have a : act P '' convexHull ℝ D = convexHull ℝ (act P '' D) := f.image_convexHull D
  rw [body,body,← a]
  exact Subset.antisymm (image_closure_subset_closure_image h.continuous)
    (closure_minimal (image_mono subset_closure) (h.isClosedEmbedding.isClosedMap _ isClosed_closure))

theorem Fixed.hull (p : Fixed D P) : Fixed (body D) P :=
  ⟨p.iso,by rw [act_body p.iso,p.shape]⟩

theorem supports_hull (a : Supports D n x) : Supports (body D) n x := by
  let g := innerSL ℝ n
  have h : D ⊆ {w | g w ≤ g x} := fun y hy => a.2 y hy
  exact ⟨subset_closure (subset_convexHull ℝ D a.1),fun y hy =>
    closure_minimal (convexHull_min h (convex_halfSpace_le g.toLinearMap.isLinear (g x)))
      (isClosed_le g.continuous continuous_const) hy⟩

theorem fixed_closed (k : IsCompact D) : IsClosed {P | Fixed D P} := by
  let O := ⋂ x, ⋂ y, {P : Frame | dist (act P x) (act P y) = dist x y}
  let K := ⋂ x ∈ D, {P : Frame | act P x ∈ D}
  have d (x : Space) : Continuous (fun P => act P x) :=
    act_continuous.comp (continuous_id.prodMk continuous_const)
  have o : IsClosed O := isClosed_iInter fun x => isClosed_iInter fun y =>
    isClosed_eq ((d x).dist (d y)) continuous_const
  have l : IsClosed K := isClosed_iInter fun x => isClosed_iInter fun _ =>
    k.isClosed.preimage (d x)
  suffices {P | Fixed D P} = O ∩ K from this ▸ o.inter l
  ext P
  simp only [O,K,mem_inter_iff,mem_iInter,mem_ofPred_eq]
  constructor
  · exact fun h => ⟨h.iso.dist_eq,fun x hx => h.shape.subset (mem_image_of_mem (act P) hx)⟩
  intro h
  have j := Isometry.of_dist_eq h.1
  exact ⟨j,isometric_onto k j (fun x hx => h.2 x hx)⟩

/-- A minimizer in the full affine operator norm, allowed to vary
with every observed image. -/
structure Aligned (D : Set Space) (B P : Frame) : Prop where
  fixed : Fixed D P
  least : ∀ U, Fixed D U → ‖B-P‖ ≤ ‖B-U‖

theorem align (k : IsCompact D) (B : Frame) : ∃ P, Aligned D B P := by
  let I : Frame := (ContinuousLinearMap.id ℝ Space,0)
  have e : act I = id := funext fun x => add_zero x
  have f : Fixed D I := ⟨by rw [e]; exact fun _ _ => rfl,by rw [e,image_id]⟩
  let K := {P | Fixed D P} ∩ closedBall B ‖B-I‖
  have q : IsCompact K := (isCompact_closedBall _ _).inter_left (fixed_closed k)
  have g : I ∈ K := ⟨f,by rw [mem_closedBall,dist_comm,dist_eq_norm]⟩
  obtain ⟨P,⟨p,h⟩,m⟩ := q.exists_isMinOn ⟨I,g⟩
    (continuous_const (y:=B) |>.sub continuous_id |>.norm).continuousOn
  refine ⟨P,p,fun U u => ?_⟩
  rcases le_total ‖B-U‖ ‖B-I‖ with i|i
  · exact m (show U ∈ K from ⟨u,by rwa [mem_closedBall,dist_comm,dist_eq_norm]⟩)
  exact (m g).trans i

theorem aligned_limit (l : Tendsto C atTop (𝓝 P)) (p : Fixed D P)
    (a : ∀ i, Aligned D (C i) (S i)) : Tendsto S atTop (𝓝 P) := by
  have h : Tendsto (fun i => dist (C i) (S i)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => dist_nonneg)
      (fun i => show dist (C i) (S i) ≤ dist (C i) P by
        rw [dist_eq_norm,dist_eq_norm]; exact (a i).least P p)
    exact tendsto_iff_dist_tendsto_zero.mp l
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg)
    (fun i => dist_triangle (S i) (C i) P)
  simpa only [dist_comm (C _) (S _),zero_add] using
    h.add (tendsto_iff_dist_tendsto_zero.mp l)

end Pose

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
