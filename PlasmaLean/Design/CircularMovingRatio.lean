/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapThreePencil

/-! # Uniform arithmetic threshold for moving comparisons -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Real

theorem three_ratio_cap {r R m M η : ℝ} (pr : 0 < r) (_pm : 0 < m) (pM : 0 < M) (pe : 0 < η) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ η ∧ γ₀ ≤ 1 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ C : ℝ,
      ∀ᶠ D : ℝ in 𝓝[>] 0, 8192 * threeRatio D C r R (1/2) 2 m M * γ ≤ min η 1 := by
  let L := 8192 * threeRatio 0 0 r R (1/2) 2 m M
  have pl : 0 < L := by
    simp only [L,threeRatio,mul_zero,sub_zero,add_zero]
    positivity
  obtain ⟨γ₀,pg,hg⟩ := exists_between
    (show 0 < min (min η 1) (min η 1 / L) by positivity)
  obtain ⟨h,h'⟩ := lt_min_iff.mp hg
  refine ⟨γ₀,pg,(lt_min_iff.mp h).1.le,(lt_min_iff.mp h).2.le,?_⟩
  intro γ _ bound C
  have init : 8192 * threeRatio 0 C r R (1/2) 2 m M * γ < min η 1 := by
    simpa [L,threeRatio,mul_comm γ] using (lt_div_iff₀ pl).mp (bound.trans_lt h')
  have nz : min (r-C*0) (1/(M*2^2)) ≠ 0 := by
    simp only [mul_zero,sub_zero]
    exact ne_of_gt (by positivity)
  have c : ContinuousAt (fun D => 8192 * threeRatio D C r R (1/2) 2 m M * γ) 0 := by
    unfold threeRatio
    fun_prop (disch := assumption)
  exact ((c.eventually (gt_mem_nhds init)).filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le

end PlasmaLean.Circular.CoilControl
