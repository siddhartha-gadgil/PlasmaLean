/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularSkewCompact

/-! # Lifting every finite pair of rates to the compact set -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Resolved.Onset.Skew

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : Space →L[ℝ] E} {C : Space →L[ℝ] E × E}
variable {e : Space} {w : E × E} {s t r ρ σ : ℝ}



theorem compact_scale (p : 0 ≤ s) : (1+s)⁻¹ ∈ Icc (0:ℝ) 1 :=
  ⟨by positivity,inv_le_one_of_one_le₀ (by linarith)⟩

theorem compact_scale_norm (w : E × E) :
    (1+‖w‖)⁻¹ + ‖(1+‖w‖)⁻¹ • w‖ = 1 := by
  rw [norm_smul,Real.norm_of_nonneg (compact_scale (norm_nonneg w)).1]
  have i : 0 < 1+‖w‖ := by positivity
  field_simp

theorem rate_proportions (i : 0 ≤ s) (j : 0 ≤ t) :
    ∃ σ ∈ Icc (0:ℝ) 1, s = (s+t)*σ ∧ t = (s+t)*(1-σ) := by
  rcases (add_nonneg i j).eq_or_lt with h | h
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith,by linarith⟩
  have e := mul_div_cancel₀ s h.ne'
  exact ⟨s/(s+t),⟨div_nonneg i h.le,(div_le_one h).mpr (by linarith)⟩,e.symm,
    by rw [mul_sub,mul_one,e]; ring⟩

theorem lift {T : ℝ} (n : ‖e‖ = 1) (m : 0 ≤ T) (i : σ ∈ Icc (0:ℝ) 1) :
    let y := T • C e
    let r := (1+‖y‖)⁻¹
    (e,σ,r,(1+T)⁻¹,r • y) ∈ trials C := by
  intro y r
  have p := compact_scale (norm_nonneg y)
  have q : r + ‖r • y‖ = 1 := compact_scale_norm y
  have l : y ∈ C.toLinearMap.range := Submodule.smul_mem _ _ ⟨e,rfl⟩
  have g : ‖r • y‖ ≤ 1 := by rw [← q]; exact le_add_of_nonneg_left p.1
  have a : r • y ∈ compactRange C := range_mem.mpr ⟨Submodule.smul_mem _ _ l,g⟩
  refine ⟨⟨⟨mem_sphere_zero_iff_norm.mpr n,i,p,compact_scale m,a⟩,q⟩,?_⟩
  change (1+T)⁻¹ • (r • (T • C e)) = (r*(1-(1+T)⁻¹)) • C e
  rw [smul_smul,smul_smul]
  congr 1
  have h : 0 < 1+T := by positivity
  field_simp
  ring

end Resolved.Onset.Skew

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
