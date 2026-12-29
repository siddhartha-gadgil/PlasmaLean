/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyWeight

/-! # The weighted test outside the interior transition region -/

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

open Material WallVacuum Interior
namespace Homology

open Drift

variable {φ : Space → ℝ} {k : ℝ} {P : ℝ → Space ≃ₜ Space} {t : ℝ}
    {D E : Set Space} {μ p ρ γ : ℝ} {B V X Z : Space → Space}

theorem Slice.low_work (h : Slice φ k P t) (d : Continuous φ) {x : Space}
    (hx : φ x < 7/32) (B V : Space → Space) (μ p ρ : ℝ) :
    piolaWork B P μ p ρ (4/3) t V x = first V B (μ*p) x := by
  have g := h.low_F d hx
  have j : Material.J P t x = 1 := by
    rw [Material.J,g]
    exact LinearMap.det_id
  rw [piolaWork,piolaAt,contract_piola,stress_image (h.positive x),contract_cauchy,
    j,g,(h.low _ hx).2]
  simp [first,fieldDiv,total,ContinuousLinearMap.det]
  exact real_inner_comm ..

theorem Slice.off_work (h : Slice φ k P t) (d : Continuous φ) {x : Space}
    (hx : x ∉ transition φ) (B V : Space → Space) (μ p ρ : ℝ) :
    piolaWork B P μ p ρ (4/3) t V x = first (adjust φ (a k t) V) B (μ*p) x := by
  by_cases b : φ x < 7/32
  · have e : ∀ᶠ y in 𝓝 x, multiplier φ (a k t) y = 1 := by
      filter_upwards [d.continuousAt.eventually (gt_mem_nhds b)] with y hy
      exact Homology.low hy _
    rw [h.low_work d b,first_weight e,one_mul]
  have v : 25/32 < φ x := lt_of_not_ge (fun m => hx ⟨le_of_not_gt b,m⟩)
  have e : ∀ᶠ y in 𝓝 x, multiplier φ (a k t) y = (a k t)⁻¹^2 := by
    filter_upwards [d.continuousAt.eventually (lt_mem_nhds v)] with y hy
    exact Homology.high hy _
  rw [h.inner_work d v,first_weight e]

end Homology
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
