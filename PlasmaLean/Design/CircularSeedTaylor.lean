/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMetricBounds

/-! # Global Taylor bound for the lifted seed primitive -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology


open Fields Forms Contract
open scoped RealInnerProductSpace

theorem seed_taylor {G : ℝ × ℝ → ℝ} {m : ℝ}
    (cg : ContDiff ℝ 2 G)
    (gx : ∀ x t, G (x+2*π,t) = G (x,t)) (gt : ∀ x t, G (x,t+2*π) = G (x,t)+m) :
    ∃ C : ℝ, 0 < C ∧ (∀ x y, |G x - G y| ≤ C*‖x-y‖) ∧
      ∀ x y, G x-G y ≤ fderiv ℝ G x (x-y) + C*‖x-y‖^2 := by
  have shift (a : ℝ × ℝ) (c : ℝ) (h : ∀ q, G (q+a) = G q + c) (q : ℝ × ℝ) :
      fderiv ℝ G (q+a) = fderiv ℝ G q := by
    rw [← fderiv_comp_add_right,funext h,fderiv_add_const]
  have cd : ContDiff ℝ 1 (fderiv ℝ G) := cg.fderiv_right (by norm_num)
  obtain ⟨C,pc,b,lip⟩ := periodic_diff_bounds cd
    (fun x t => by simpa using shift (2*π,0) 0 (by rintro ⟨a,b⟩; simp [gx]) (x,t))
    (fun x t => by simpa using shift (0,2*π) m (by rintro ⟨a,b⟩; simp [gt]) (x,t))
  have dg := cg.differentiable (by norm_num)
  refine ⟨C,pc,?_,?_⟩
  · have l : LipschitzWith ⟨C,pc.le⟩ G := lipschitzWith_of_nnNorm_fderiv_le dg b
    intro x y
    have e : dist (G x) (G y) ≤ C * dist x y := l.dist_le_mul x y
    simpa only [Real.norm_eq_abs,dist_eq_norm] using e
  intro x y
  let γ := fun t : ℝ => x + t • (y-x)
  have d (t : ℝ) : HasDerivAt (G ∘ γ) (fderiv ℝ G (γ t) (y-x)) t := by
    apply (dg (γ t)).hasFDerivAt.comp_hasDerivAt
    simpa [γ] using (((hasDerivAt_id' t).smul_const (y-x)).const_add x)
  have c : Continuous (G ∘ γ) := continuous_iff_continuousAt.mpr fun t => (d t).continuousAt
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope (G ∘ γ)
    (fun t => fderiv ℝ G (γ t) (y-x)) zero_lt_one c.continuousOn (fun t _ => d t)
  have eq' : fderiv ℝ G (γ t) (y-x) = G y - G x := by simpa [γ] using eq
  have near : ‖γ t - x‖ ≤ ‖x-y‖ := by
    unfold γ
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.1.le,norm_sub_rev y x]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
  have rem : (fderiv ℝ G (γ t) - fderiv ℝ G x) (x-y) ≤ C*‖x-y‖^2 := by
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs,sq,← mul_assoc]
    apply (ContinuousLinearMap.le_opNorm _ _).trans
    exact mul_le_mul_of_nonneg_right
      ((lip _ _).trans (mul_le_mul_of_nonneg_left near pc.le)) (norm_nonneg _)
  have e : fderiv ℝ G (γ t) (x-y) = -(G y - G x) := by rw [← neg_sub y x,map_neg,eq']
  rw [sub_apply,e] at rem
  linarith

end PlasmaLean.Circular.Construction.Flow
