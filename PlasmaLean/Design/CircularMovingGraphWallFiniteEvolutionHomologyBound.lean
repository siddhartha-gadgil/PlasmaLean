/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyParticle

/-! # Bounds allowing a common positive lifetime for all affine rates -/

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

variable {C R : ℝ}

theorem scale_bound (l : 0 < L) (r : k ∈ Icc (-L) L) (g : t ∈ Icc 0 (1/(2*L))) :
    |a k t - 1| ≤ 1/2 ∧ 1/2 ≤ a k t := by
  have j : L*t ≤ 1/2 := by
    have b := (le_div_iff₀ (by positivity : 0 < 2*L)).mp g.2
    linarith only [b]
  have b : |a k t - 1| ≤ 1/2 := by
    rw [a,add_sub_cancel_left,abs_mul,abs_of_nonneg g.1]
    exact (mul_le_mul_of_nonneg_right (abs_le.mpr r) g.1).trans j
  exact ⟨b,by linarith only [(abs_le.mp b).1]⟩

theorem bounded_support (s : HasCompactSupport φ) :
    ∃ R > (0:ℝ), ∀ x ∈ tsupport φ, ‖x‖ ≤ R := by
  obtain ⟨R,b⟩ := s.isCompact.isBounded.exists_norm_le
  exact ⟨max 1 R,lt_max_of_lt_left one_pos,fun x hx => (b x hx).trans (le_max_right _ _)⟩

theorem radial_bound (g : 1/2 ≤ a k t) (r : |k| ≤ L) (m : ‖x‖ ≤ R) :
    ‖radial k t x‖ ≤ 2*L*R := by
  have p : 0 < a k t := by linarith only [g]
  have l := (abs_nonneg _).trans r
  rw [radial,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos p]
  have b : |k| / a k t ≤ 2 * L := (div_le_iff₀ p).mpr (by
    nlinarith only [r,mul_le_mul_of_nonneg_left g l])
  exact mul_le_mul b m (norm_nonneg _) (by positivity)

theorem joined_bound (d : ∀ x ∈ tsupport φ, ‖x‖ ≤ R)
    (g : 1/2 ≤ a k t) (r : |k| ≤ L) (p : 0 ≤ C)
    (m : ∀ x ∈ Drift.band φ (1/8) (7/8), ‖U t x‖ ≤ C) (x : Space) :
    ‖joined φ k U t x‖ ≤ max C (2*L*R) := by
  unfold joined
  split
  · rw [norm_zero]
    exact le_max_of_le_left p
  split
  · have j : x ∈ tsupport φ := subset_closure (show φ x ≠ 0 by linarith)
    exact le_max_of_le_right (radial_bound g r (d x j))
  exact le_max_of_le_left (m x ⟨by linarith,by linarith⟩)

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
