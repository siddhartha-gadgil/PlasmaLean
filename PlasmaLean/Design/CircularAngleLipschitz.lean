/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGermGeometry
public import PlasmaLean.Design.CircularMetricBounds

/-! # Uniform angular Lipschitz estimate for ambient traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Real Set Fields PlasmaLean.Circular.CoilControl.Newton
open scoped RealInnerProductSpace

theorem angle_lipschitz {K : Map3} {D : ℝ} (ak : AnalyticOnNhd ℝ K univ)
    (kx : ∀ a u, K (a+2*π,u)=K (a,u)) (ku : ∀ a u, K (a,u+2*π)=K (a,u)) (pd : 0 < D) :
    ∃ L : ℝ, 0 < L ∧ ∀ (Y : Space → Space), (∀ z, DifferentiableAt ℝ Y (K z)) →
      (∀ z, ‖Y (K z)‖ ≤ D) → (∀ z, ‖fderiv ℝ Y (K z)‖ ≤ D) →
      ∀ z w, |⟪Y (K z), fderiv ℝ K z (1,0)⟫ - ⟪Y (K w), fderiv ℝ K w (1,0)⟫| ≤ L * ‖z-w‖ := by
  have shift (a : ℝ × ℝ) (h : ∀ q, K (q+a) = K q) (q : ℝ × ℝ) :
      fderiv ℝ K (q+a) = fderiv ℝ K q := by
    rw [← fderiv_comp_add_right,funext h]
  have ck : ContDiff ℝ 2 K := ak.contDiff
  obtain ⟨C,pc,bd,lip⟩ := periodic_diff_bounds
    (ck.fderiv_right (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2))
    (fun x t => by simpa using shift (2*π,0) (by rintro ⟨a,b⟩; simp [kx]) (x,t))
    (fun x t => by simpa using shift (0,2*π) (by rintro ⟨a,b⟩; simp [ku]) (x,t))
  refine ⟨D*C*C+D*C,by positivity,?_⟩
  intro Y dy by' bdy z w
  have dk := ck.differentiable (by norm_num)
  have d (x) : ‖fderiv ℝ (Y ∘ K) x‖ ≤ D*C := by
    rw [fderiv_comp _ (dy x) (dk x)]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (bdy x) (bd x) (norm_nonneg _) pd.le)
  have e := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le (f := Y ∘ K)
    (fun x _ => (dy x).comp x (dk x)) (fun x _ => d x) (mem_univ w) (mem_univ z)
  have bz : ‖fderiv ℝ K z (1,0)‖ ≤ C := by
    simpa [Prod.norm_def] using ((fderiv ℝ K z).le_opNorm ((1,0) : ℝ × ℝ)).trans
      (mul_le_mul_of_nonneg_right (bd z) (norm_nonneg _))
  have diff : ‖fderiv ℝ K z (1,0) - fderiv ℝ K w (1,0)‖ ≤ C*‖z-w‖ := by
    simpa [Prod.norm_def] using ((fderiv ℝ K z - fderiv ℝ K w).le_opNorm ((1,0) : ℝ × ℝ)).trans
      (mul_le_mul_of_nonneg_right (lip z w) (norm_nonneg _))
  rw [show ⟪Y (K z), fderiv ℝ K z (1,0)⟫ - ⟪Y (K w), fderiv ℝ K w (1,0)⟫ =
      ⟪Y (K z) - Y (K w), fderiv ℝ K z (1,0)⟫ +
      ⟪Y (K w), fderiv ℝ K z (1,0) - fderiv ℝ K w (1,0)⟫ by
        rw [inner_sub_left,inner_sub_right]; ring]
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul e bz (norm_nonneg _) (by positivity)))
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul (by' w) diff (norm_nonneg _) pd.le))).trans_eq ?_)
  ring

end PlasmaLean.Circular.Construction.Flow
