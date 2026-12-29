/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyVolume

/-! # Exact diameter change obstructs any rigid motion of the same surface -/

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


/-- Restriction of a material map to its inner closure. -/
structure RadialMap (D : Set Space) (k : ℝ) (P : ℝ → Space ≃ₜ Space) (t : ℝ) : Prop where
  scale : 0 < a k t
  map : ∀ x ∈ closure D, P t x = a k t • x

theorem Slice.radial_map (h : Slice φ k P t) (d : Drift.Cut φ D E) : RadialMap D k P t :=
  ⟨h.scale,fun _ hx => (h.core_state d hx 0).1⟩

theorem RadialMap.pair (h : RadialMap D k P t) (hx : x ∈ closure D)
    {y : Space} (hy : y ∈ closure D) : dist (P t x) (P t y) = a k t * dist x y := by
  rw [dist_eq_norm,h.map _ hx,h.map _ hy,
    ← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos h.scale,dist_eq_norm]

theorem RadialMap.diameter (h : RadialMap D k P t) (c : IsCompact K)
    (m : K ⊆ closure D) : diam (P t '' K) = a k t * diam K := by
  apply le_antisymm
  · apply diam_le_of_forall_dist_le (mul_nonneg h.scale.le diam_nonneg)
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [h.pair (m hx) (m hy)]
    exact mul_le_mul_of_nonneg_left (dist_le_diam_of_mem c.isBounded hx hy) h.scale.le
  rw [mul_comm,← le_div_iff₀ h.scale]
  apply diam_le_of_forall_dist_le (div_nonneg diam_nonneg h.scale.le)
  intro x hx y hy
  rw [le_div_iff₀ h.scale,mul_comm,← h.pair (m hx) (m hy)]
  exact dist_le_diam_of_mem (c.image (P t).continuous).isBounded
    (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)

theorem RadialMap.no_isometry (h : RadialMap D k P t) (g : RadialMap D k P s)
    (c : IsCompact K) (m : K ⊆ closure D) (b : K.Nontrivial)
    (n : k ≠ 0) (w : t ≠ s) {f : Space → Space} (i : Isometry f) :
    f '' (P t '' K) ≠ P s '' K := by
  intro j
  have a₀ := i.diam_image (P t '' K)
  rw [j,h.diameter c m,g.diameter c m] at a₀
  have u := mul_right_cancel₀ (diam_pos b c.isBounded).ne' a₀
  unfold a at u
  exact w (mul_left_cancel₀ n (add_left_cancel u)).symm

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
