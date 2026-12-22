/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStressScale

/-! # Normalizing both pressure jumps at a common amplitude -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology MeasureTheory

theorem normalize_pressures {T : Set ℝ} {μ P H t L M ε : ℝ}
    (pm : 0 < μ) (ph : H < P) (pt : 0 < t) (pl : 0 < L)
    (eq : L^2*t = μ*(P-H)) (ml : M < L) (pe : 0 < ε)
    (dense : Tendsto (fun h => (volume (T ∩ Ioc 0 h)).toReal / h) (𝓝[>] 0) (𝓝 1)) :
    ∃ s ∈ T, ∃ l Q : ℝ, 0 < l ∧ M < l ∧ H < Q ∧ Q < P ∧ Q-H < ε ∧
      l^2*t = μ*(P-Q) ∧ l^2*s = μ*(Q-H) := by
  let l := fun s : ℝ => Real.sqrt (μ*(P-H)/(t+s))
  have h0 : l 0 = L := by
    unfold l
    rw [add_zero,← eq,mul_div_cancel_right₀ _ pt.ne',Real.sqrt_sq pl.le]
  have c : ContinuousAt l 0 := by
    unfold l
    fun_prop (disch := simpa using pt.ne')
  have e : ContinuousAt (fun s => l s ^ 2 * s / μ) 0 := by fun_prop
  have near : ∀ᶠ s in 𝓝 (0:ℝ), M < l s ∧ l s ^ 2 * s / μ < ε :=
    (c.eventually (lt_mem_nhds (h0 ▸ ml : M < l 0))).and
      (e.eventually (gt_mem_nhds (by simp [pe])))
  obtain ⟨δ,pδ,sub⟩ := Metric.mem_nhds_iff.mp near
  have tiny : ∀ᶠ h : ℝ in 𝓝[>] 0, h < δ :=
    (gt_mem_nhds pδ : ∀ᶠ h in 𝓝 (0:ℝ), h < δ).filter_mono nhdsWithin_le_nhds
  obtain ⟨h,hh,hv⟩ := (tiny.and (dense.eventually (lt_mem_nhds zero_lt_one))).exists
  have ne : (T ∩ Ioc 0 h).Nonempty := by
    by_contra hn
    simp [Set.not_nonempty_iff_eq_empty.mp hn] at hv
  obtain ⟨s,hs,ps,sh⟩ := ne
  obtain ⟨big,small⟩ := sub (show s ∈ Metric.ball (0:ℝ) δ by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ps]
    exact sh.trans_lt hh)
  have d := sub_pos.mpr ph
  have pos : 0 < l s := by unfold l; positivity
  have total : l s ^ 2 * (t+s) = μ*(P-H) := by
    unfold l
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]
  let Q := H+l s^2*s/μ
  have right : l s^2*s = μ*(Q-H) := by
    unfold Q
    rw [add_sub_cancel_left,mul_div_cancel₀ _ pm.ne']
  have left : l s^2*t = μ*(P-Q) := by linarith
  refine ⟨s,hs,l s,Q,pos,big,?_,?_,?_,left,right⟩
  · exact sub_pos.mp (pos_of_mul_pos_right (right ▸ mul_pos (sq_pos_of_pos pos) ps) pm.le)
  · exact sub_pos.mp (pos_of_mul_pos_right (left ▸ mul_pos (sq_pos_of_pos pos) pt) pm.le)
  · simpa [Q] using small

end PlasmaLean.Circular.Construction.Flow.Persist
