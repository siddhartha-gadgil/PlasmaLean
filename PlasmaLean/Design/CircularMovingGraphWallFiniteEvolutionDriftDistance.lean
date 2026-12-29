/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftChart

/-! # Exact displacement of a translating sheet as a set -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum

namespace Drift
open Interior

variable {Ω D E : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {μ p ρ γ t : ℝ} {B : Space → Space} {x : Space}
    {N : ℝ → Space → ℝ} {U G : ℝ → Space → Space}

variable {φ : Space → ℝ} {c : Space} {T : ℝ}

variable {s : ℝ}

theorem Slice.shift (h : Slice φ c P t) (d : Cut φ D E) (hx : x ∈ closure D) :
    P t x = x + t • c := by
  have a : φ x = 1 := d.core hx
  exact (h.high x (by rw [a]; norm_num)).1

/-- Pairing equal labels only yields the upper bound. A point maximizing
the scalar product with the displacement attains the lower bound
against every label in the other copy of the set. -/
theorem Slice.distance (h : Slice φ c P t) (g : Slice φ c P s) (d : Cut φ D E)
    {K : Set Space} (k : IsCompact K) (m : K.Nonempty) (a : K ⊆ closure D) :
    hausdorffDist (P t '' K) (P s '' K) = |t-s| * ‖c‖ := by
  let u := (t-s) • c
  have e (x y) (hx : x ∈ K) (hy : y ∈ K) :
      dist (P t x) (P s y) = ‖(x-y)+u‖ := by
    rw [dist_eq_norm,h.shift d (a hx),g.shift d (a hy)]
    congr 1
    dsimp only [u]
    rw [sub_smul]
    abel
  have r (x) (hx : x ∈ K) : dist (P t x) (P s x) = ‖u‖ := by
    rw [e x x hx hx,sub_self,zero_add]
  rw [← Real.norm_eq_abs,← norm_smul]
  apply le_antisymm
  · refine hausdorffDist_le_of_mem_dist (norm_nonneg _) ?_ ?_
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨_,mem_image_of_mem _ hx,(r x hx).le⟩
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,mem_image_of_mem _ hx,(dist_comm _ _).le.trans (r x hx).le⟩
  obtain ⟨x,hx,j⟩ := k.exists_isMaxOn (f := fun x => ⟪x,u⟫) m
    (continuous_id.inner continuous_const).continuousOn
  have b := hausdorffEDist_ne_top_of_nonempty_of_bounded (m.image (P t)) (m.image (P s))
    (k.image (P t).continuous).isBounded (k.image (P s).continuous).isBounded
  refine le_trans ?_ (infDist_le_hausdorffDist_of_mem (mem_image_of_mem _ hx) b)
  apply (le_infDist (m.image (P s))).mpr
  rintro _ ⟨y,hy,rfl⟩
  rw [e x y hx hy]
  have q : 0 ≤ ⟪x-y,u⟫ := by rw [inner_sub_left]; exact sub_nonneg.mpr (j hy)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_add_sq_real]
  linarith only [sq_nonneg ‖x-y‖,q]

end Drift

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
