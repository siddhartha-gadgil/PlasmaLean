/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularAnchorQuadratic

/-! # Global bounds from two-sided quadratic contact -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Fields Forms Contract
open scoped RealInnerProductSpace


variable {A : ℝ × ℝ → ℝ × ℝ →L[ℝ] Space} {F G : ℝ × ℝ → ℝ}
variable {c C D r ε : ℝ} {q : ℝ × ℝ}

variable {R : ℝ} {L : NNReal} {P : ℝ × ℝ →L[ℝ] ℝ}


variable {B : ℝ} {y : ℝ × ℝ}

theorem QuadraticContact.global_bound (h : QuadraticContact F q B) (pb : 0 < B)
    (lf : LipschitzWith L F) (p : Reachable F y P)
    (upper : ∀ v : ℝ × ℝ, ‖v‖ ≤ 1 → F (y+v)-F y-P v ≤ B/2*‖v‖^2) :
    ‖P-fderiv ℝ F q‖ ≤ max (3*B) (4*(L:ℝ))*‖y-q‖ := by
  by_cases small : ‖y-q‖ < 1/2
  · exact (h.compare pb small upper).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  obtain ⟨x,_,_,tx⟩ := p
  have bp : ‖P‖ ≤ (L:ℝ) := le_of_tendsto tx.norm
    (Eventually.of_forall fun _ => norm_fderiv_le_of_lipschitz ℝ lf)
  have bq : ‖fderiv ℝ F q‖ ≤ (L:ℝ) := norm_fderiv_le_of_lipschitz ℝ lf
  apply (norm_sub_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  linarith [mul_le_mul_of_nonneg_left (le_of_not_gt small) (NNReal.coe_nonneg L)]

theorem QuadraticUpper.two_sided (sc : QuadraticUpper F B) (rev : QuadraticUpper (-F) B)
    (pb : 0 < B) (lf : LipschitzWith L F) (df : Differentiable ℝ F) (q : ℝ × ℝ) :
    QuadraticContact F q B := by
  intro v hv
  have r : Reachable F q (fderiv ℝ F q) :=
    ⟨fun _ => q,fun _ => df q,tendsto_const_nhds,tendsto_const_nhds⟩
  have n : Reachable (-F) q (fderiv ℝ (-F) q) :=
    ⟨fun _ => q,fun _ => df.neg q,tendsto_const_nhds,tendsto_const_nhds⟩
  have b := rev.support pb lf.neg n v hv
  rw [fderiv_neg] at b
  simp only [Pi.neg_apply,neg_apply] at b
  exact abs_le.mpr ⟨by linarith,sc.support pb lf r v hv⟩

end PlasmaLean.Circular.Construction.Flow
