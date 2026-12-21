/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Circular.TubeFlow

/-! # Fundamental solution of the operator variational equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.FlowVariation
open Set Metric Filter Topology

/-- A continuous family of bounded linear operators on a closed time interval
admits a fundamental solution with two-sided derivatives up to the endpoints. -/
theorem fundamental {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 ≤ T) {A : ℝ → E →L[ℝ] E} (ha : ContinuousOn A (Icc (-T) T)) :
    ∃ J : ℝ → E →L[ℝ] E, J 0 = ContinuousLinearMap.id ℝ E ∧
      ∀ t ∈ Icc (-T) T, HasDerivAt J ((A t).comp (J t)) t := by
  let B := IccExtend (neg_le_self hT) (fun t => A t)
  have cb : Continuous B :=
    continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp ha)
  let F := fun t (x : E →L[ℝ] E) => (B t).comp x
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := -T-1) (b := T+1)).exists_bound_of_continuousOn
    cb.continuousOn
  let K : NNReal := ⟨|M|,abs_nonneg _⟩
  have lip (t : ℝ) (ht : t ∈ Icc (-T-1) (T+1)) : LipschitzWith K (F t) := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro x y
    have he : F t x - F t y = (B t).comp (x-y) := by ext; simp [F]
    rw [he]
    exact ((B t).opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_right ((hM t ht).trans (le_abs_self _)) (norm_nonneg _))
  have small := TubeFlow.small_trajectories (f := F) hT (r := 1) one_pos
    (fun _ _ => by ext; simp [F])
    (fun x _ => (cb.clm_comp continuous_const).continuousOn)
    (fun t ht => (lip t ht).lipschitzOnWith)
  let I := ContinuousLinearMap.id ℝ E
  have lim : Tendsto (fun e : ℝ => e • I) (𝓝[≠] 0) (𝓝 0) := by
    have c : Continuous (fun e : ℝ => e • I) := by fun_prop
    simpa only [zero_smul] using (c.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  obtain ⟨e,he,J,h0,hJ⟩ := (eventually_mem_nhdsWithin.and (lim.eventually small)).exists
  refine ⟨fun t => e⁻¹ • J t,by simp only [h0,inv_smul_smul₀ (show e ≠ 0 from he),I],?_⟩
  intro t ht
  have eq : (A t).comp (e⁻¹ • J t) = e⁻¹ • F t (J t) := by
    ext
    simp only [F,B,IccExtend_of_mem _ _ ht,ContinuousLinearMap.comp_apply,
      smul_apply,map_smul]
  rw [eq]
  exact (hJ t ht).2.const_smul e⁻¹

end PlasmaLean.Circular.FlowVariation
