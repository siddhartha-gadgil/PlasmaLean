/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPressureAE

/-! # A strict improvement from a differentiable lower test -/

public section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields Metric

variable {A : (ℝ × ℝ) → (ℝ × ℝ →L[ℝ] Space)} {F G : ℝ × ℝ → ℝ} {q : ℝ × ℝ}

theorem lower_tent (ca : Continuous A) (dg : DifferentiableAt ℝ G q)
    (touch : G q = F q) (below : ∀ᶠ x in 𝓝 q, G x ≤ F x)
    (strict : ∀ v : ℝ × ℝ, v ≠ 0 → fderiv ℝ G q v < ‖A q v‖) {ε : ℝ} (ep : 0 < ε) :
    ∃ (r δ : ℝ) (H : ℝ × ℝ → ℝ), 0 < r ∧ r < ε ∧ 0 < δ ∧ F q < H q ∧ Continuous H ∧
      (∀ x ∈ Metric.sphere q r, H x ≤ F x) ∧
      ∀ x ∈ Metric.closedBall q r, ∀ y ∈ Metric.closedBall q r,
        ∀ z ∈ Metric.closedBall q r, H y - H x + δ * ‖y-x‖ ≤ ‖A z (y-x)‖ := by
  obtain ⟨a,pa,good⟩ := nhds_basis_closedBall.mem_iff.mp below
  obtain ⟨r,δ,H,pr,lt,p,up,cont,edge,bd⟩ :=
    strict_tent_margin ca dg strict (lt_min pa ep)
  obtain ⟨ra,re⟩ := lt_min_iff.mp lt
  refine ⟨r,δ,H,pr,re,p,touch ▸ up,cont,?_,bd⟩
  intro x hx
  exact (edge x hx).trans (good (closedBall_subset_closedBall ra.le (sphere_subset_closedBall hx)))

end PlasmaLean.Circular.Construction.Flow
