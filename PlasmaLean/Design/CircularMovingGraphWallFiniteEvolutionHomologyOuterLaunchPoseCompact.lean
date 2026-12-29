/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchPoseData

/-! # Compactness of arbitrary observed rigid frames -/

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


theorem compact_frames (k : IsCompact D) (j : D.Nonempty)
    (c : Regular Q) (e : Q 0 = Homeomorph.refl _)
    (h : Tendsto r atTop (𝓝 0)) (b : ∀ i, Fits D Q w (r i) (C i)) :
    ∃ P, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (C ∘ φ) atTop (𝓝 P) := by
  obtain ⟨x,hx⟩ := j
  have l := shifted_limit c e h (tendsto_const_nhds (x:=x)) w
  obtain ⟨M,m⟩ := l.norm.bddAbove_range
  obtain ⟨N,n⟩ := k.exists_bound_of_continuousOn continuous_id.continuousOn
  have y (i : ℕ) : C i ∈ closedBall (0:Frame) (max 1 (M+N)) := by
    obtain ⟨v,hv,p⟩ := (b i).shape.symm.subset (mem_image_of_mem (shifted Q w (r i)) hx)
    rw [mem_closedBall,dist_zero_right,Prod.norm_def]
    apply max_le_max
    · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro z
      rw [iso_norm (b i).iso,one_mul]
    have q : (C i).2 = shifted Q w (r i) x - (C i).1 v := by
      rw [← p,act,add_sub_cancel_left]
    rw [q]
    exact (norm_sub_le _ _).trans
      (add_le_add (m (mem_range_self i)) ((iso_norm (b i).iso v).trans_le (n v hv)))
  obtain ⟨P,_,φ,i,r⟩ := (isCompact_closedBall _ _).tendsto_subseq y
  exact ⟨P,φ,i,r⟩

theorem fixed_limit (k : IsCompact D)
    (c : Regular Q) (e : Q 0 = Homeomorph.refl _)
    (h : Tendsto r atTop (𝓝 0)) (b : ∀ i, Fits D Q w (r i) (C i))
    (l : Tendsto C atTop (𝓝 P)) : Fixed D P := by
  have d (x : Space) : Tendsto (fun i => act (C i) x) atTop (𝓝 (act P x)) :=
    act_limit l tendsto_const_nhds
  have u : Isometry (act P) := by
    apply Isometry.of_dist_eq
    intro x y
    exact tendsto_nhds_unique ((d x).dist (d y))
      (tendsto_const_nhds.congr' (Eventually.of_forall fun i => ((b i).iso.dist_eq x y).symm))
  refine ⟨u,isometric_onto k u ?_⟩
  intro x hx
  choose y a f using fun i =>
    (b i).shape.subset (mem_image_of_mem (act (C i)) hx)
  obtain ⟨z,hz,φ,m,v⟩ := k.tendsto_subseq a
  have l := shifted_limit c e (h.comp m.tendsto_atTop) v w
  have p : z = act P x := tendsto_nhds_unique l
    (((d x).comp m.tendsto_atTop).congr' (Eventually.of_forall fun i => (f (φ i)).symm))
  exact p ▸ hz

/-- Inverting an arbitrary observed isometry at a material anchor
recovers the original label in the limiting coordinates. -/
theorem label_limit {X : ℕ → Space}
    (c : Regular Q) (e : Q 0 = Homeomorph.refl _)
    (h : Tendsto r atTop (𝓝 0)) (b : ∀ i, Fits D Q w (r i) (C i))
    (l : Tendsto C atTop (𝓝 P))
    (g : ∀ i, act (C i) (X i) = shifted Q w (r i) (act P x)) :
    Tendsto X atTop (𝓝 x) := by
  have d := shifted_limit c e h (tendsto_const_nhds (x:=act P x)) w
  have j := d.dist (act_limit l (tendsto_const_nhds (x:=x)))
  rw [dist_self] at j
  rw [tendsto_iff_dist_tendsto_zero]
  exact j.congr' (Eventually.of_forall fun i => by
    change dist (shifted Q w (r i) (act P x)) (act (C i) x) = _
    rw [← g i,(b i).iso.dist_eq])

end Pose

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
