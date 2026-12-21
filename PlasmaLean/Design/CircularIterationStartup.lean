/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularIterationTrial

/-! # Starting the iteration with a ninth-order residual -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open Filter Topology

theorem startup {M K N J γ a C : ℝ} (pg : 0 < γ) (hm : 1 ≤ M) (pa : 0 < a) (pc : 0 < C) :
    ∀ᶠ σ : ℝ in 𝓝[>] 0, ∃ e : ℝ, 0 ≤ e ∧ nextCost M K N J * e ≤ σ^8/1024 ∧
      radiusCost M K * e ≤ a*σ^5/2 ∧ C*σ^9 ≤ γ*e/(2*M^4) := by
  let D := C*(2*M^4)/γ
  have pm : 0 < M := by linarith
  have f : Continuous (fun σ : ℝ => nextCost M K N J * D * σ) := by fun_prop
  have g : Continuous (fun σ : ℝ => radiusCost M K * D * σ^4) := by fun_prop
  have hf : ∀ᶠ σ : ℝ in 𝓝 0, nextCost M K N J * D * σ < 1/1024 :=
    f.continuousAt.eventually (gt_mem_nhds (by norm_num))
  have hg : ∀ᶠ σ : ℝ in 𝓝 0, radiusCost M K * D * σ^4 < a/2 :=
    g.continuousAt.eventually (gt_mem_nhds (by simpa using half_pos pa))
  filter_upwards [hf.filter_mono nhdsWithin_le_nhds,hg.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with σ hf hg ps
  change 0 < σ at ps
  refine ⟨D*σ^9,by unfold D; positivity,?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hf.le (pow_nonneg ps.le 8)]
  · linarith only [mul_le_mul_of_nonneg_right hg.le (pow_nonneg ps.le 5)]
  · unfold D
    exact le_of_eq (by field_simp)

end PlasmaLean.Circular.Construction.Flow.RotationSeries
