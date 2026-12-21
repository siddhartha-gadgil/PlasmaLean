/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularScaledPotential
public import PlasmaLean.Design.CircularScaledComposition

/-! # Uniform analytic bounds for normalized changes of potential -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Real Topology Filter Metric

theorem PotentialControl.uniform {ι : Type*} {F : ι → Label} {W₀ : Angular}
    {σ s L D M : ℝ} {ω e : ι → ℝ}
    (ctrl : ∀ i, PotentialControl (F i) W₀ s L (D*e i) (ω i))
    (an : AnalyticOnNhd ℂ W₀ (strip σ)) (hs : 0 < σ) (ps : 0 < s)
    (pd : 0 < D) (pe : ∀ i, 0 < e i) (small : ∀ i, D*e i/2 < σ/8) (cap : ∀ i, |ω i| ≤ M) :
    ∃ W : ι → Angular, (∀ x, ∃ r N : ℝ, 0 < r ∧
      (∀ i, AnalyticOnNhd ℂ (W i) (ball (embedPoint x) r)) ∧
      (∀ i, ∀ z ∈ ball (embedPoint x) r, ‖W i z‖ ≤ N)) ∧
      ∀ i, slice (W i) = (e i)⁻¹ • (F i - slice W₀) := by
  unfold PotentialControl at ctrl
  choose A Z az eq bd using ctrl
  let W : ι → Angular := fun i z => ((e i : ℂ)⁻¹) * (Z i z - W₀ z)
  refine ⟨W,?_,?_⟩
  · intro x
    obtain ⟨r,N,pr,_,sub,lip⟩ := scaled_composition an hs ps A (fun i => D*e i/2) small
      (fun i z hz => (bd i z hz).1) x
    let c := embedPoint x
    let R := min r (σ/2)
    let B := r + ‖c‖
    let K := L^2+1+(σ/8+B)+(1+M)*B
    have narrow : ball c R ⊆ ball c r := ball_subset_ball (min_le_left _ _)
    refine ⟨R,K*D + N*D/2,lt_min pr (half_pos hs),?_,?_⟩
    · intro i z hz
      have hz' : z ∈ strip σ := by
        have hc : c ∈ strip (σ-σ/2) := by simp [c,embedPoint,strip,sub_half,half_pos hs]
        have h : dist z c ≤ σ/2 := (mem_ball.mp hz).le.trans (min_le_right _ _)
        rw [dist_eq_norm] at h
        simpa only [add_sub_cancel] using strip_add hc h
      exact analyticAt_const.mul ((az i z (sub (narrow hz))).sub (an z hz'))
    intro i z hz
    have pi := pe i
    have bz : ‖z‖ ≤ B := (norm_le_norm_sub_add z c).trans
      (add_le_add_left (by rw [← dist_eq_norm]; exact (mem_ball.mp (narrow hz)).le) _)
    obtain ⟨da,dz⟩ := bd i z (sub (narrow hz))
    have ba : ‖A i z‖ ≤ σ/8+B := by
      rw [dist_eq_norm] at da
      exact (norm_le_norm_sub_add _ z.1).trans
        (add_le_add (da.trans (small i).le) ((norm_fst_le _).trans bz))
    have bk : L^2+1+‖A i z‖+(1+|ω i|)*‖z.2‖ ≤ K := by
      have pm := (abs_nonneg _).trans (cap i)
      unfold K
      have bz' := (norm_snd_le _).trans bz
      have bi := cap i
      gcongr
    have est := (dist_triangle (Z i z) (W₀ (A i z,z.2)) (W₀ z)).trans
      (add_le_add (dz.trans (mul_le_mul_of_nonneg_right bk (mul_pos pd pi).le))
        (lip i z (narrow hz)).2)
    unfold W
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi,
      inv_mul_le_iff₀ pi,← dist_eq_norm]
    exact est.trans_eq (by ring)
  · intro i
    rw [← eq i]
    funext z
    simp [W,slice,← Complex.ofReal_inv,Complex.mul_re]

end PlasmaLean.Circular.CoilControl.Newton
