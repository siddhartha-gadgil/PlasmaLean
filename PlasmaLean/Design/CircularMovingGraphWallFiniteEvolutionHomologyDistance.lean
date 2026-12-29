/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyDiameter

/-! # Exact Hausdorff distance of two homologous copies of a compact set -/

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

variable {D E W : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {μ p ρ γ t k T τ L : ℝ} {B : Space → Space} {x : Space}
    {N : ℝ → Space → ℝ} {U G : ℝ → Space → Space} {φ : Space → ℝ}

variable {s : ℝ} {K : Set Space}


theorem RadialMap.radius_lower (h : RadialMap D k P t) (g : RadialMap D k P s)
    (c : IsCompact K) (m : K ⊆ closure D) (b : x ∈ K)
    (j : IsMaxOn (fun y => ‖y‖) K x) :
    (a k t - a k s)*‖x‖ ≤ hausdorffDist (P t '' K) (P s '' K) := by
  have v : K.Nonempty := ⟨x,b⟩
  have u := hausdorffEDist_ne_top_of_nonempty_of_bounded (v.image (P t)) (v.image (P s))
    (c.image (P t).continuous).isBounded (c.image (P s).continuous).isBounded
  refine le_trans ?_ (infDist_le_hausdorffDist_of_mem (mem_image_of_mem _ b) u)
  apply (le_infDist (v.image (P s))).mpr
  rintro _ ⟨y,hy,rfl⟩
  rw [dist_eq_norm,h.map _ (m b),g.map _ (m hy)]
  apply le_trans _ (norm_sub_norm_le _ _)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos h.scale,
    abs_of_pos g.scale,sub_mul]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (j hy) g.scale.le) _

theorem RadialMap.distance (h : RadialMap D k P t) (g : RadialMap D k P s)
    (c : IsCompact K) (m : K ⊆ closure D) (b : x ∈ K)
    (j : IsMaxOn (fun y => ‖y‖) K x) :
    hausdorffDist (P t '' K) (P s '' K) = |k| * |t-s| * ‖x‖ := by
  have r (y) (hy : y ∈ K) : dist (P t y) (P s y) ≤ |a k t - a k s| * ‖x‖ := by
    rw [dist_eq_norm,h.map _ (m hy),g.map _ (m hy),
      ← sub_smul,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (j hy) (abs_nonneg _)
  rw [← abs_mul,show k * (t-s) = a k t - a k s by unfold a; ring]
  apply le_antisymm
  · refine hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
    · rintro _ ⟨y,hy,rfl⟩
      exact ⟨_,mem_image_of_mem _ hy,r y hy⟩
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨_,mem_image_of_mem _ hy,(dist_comm _ _).le.trans (r y hy)⟩
  rcases le_total (a k s) (a k t) with u|u
  · rw [abs_of_nonneg (sub_nonneg.mpr u)]
    exact h.radius_lower g c m b j
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr u),hausdorffDist_comm]
  exact g.radius_lower h c m b j

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
