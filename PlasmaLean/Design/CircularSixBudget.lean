/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRotationScale

/-! # Budget for sixth-power divisor estimates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries

def budget (σ : ℝ) := σ^4/10000

theorem budget_bounds {σ : ℝ} (p : 0 < σ) (u : σ ≤ 1) :
    0 < budget σ ∧ budget σ ≤ σ ∧ 35389440/σ^7 ≤ 48/(budget σ)^2 ∧
      990904320/σ^8 ≤ 384/(budget σ)^3 := by
  have h3 : σ^3 ≤ 1 := pow_le_one₀ p.le u
  have h4 : σ^4 ≤ 1 := pow_le_one₀ p.le u
  unfold budget
  refine ⟨by positivity,?_,?_,?_⟩
  · rw [show σ^4 = σ^3 * σ by ring]
    nlinarith
  · field_simp
    linarith
  · field_simp
    linarith

end PlasmaLean.Circular.Construction.Flow.RotationSeries
