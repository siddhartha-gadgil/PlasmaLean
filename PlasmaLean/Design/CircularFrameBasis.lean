/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularFrameTangent

/-! # Basis and coordinates in the moving frame of a graph -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open PlasmaLean.Circular.CoilControl.Newton Metric

def basis (u : Angles) (q : ℂ) : Angles →L[ℂ] Angles :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight u +
    (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight ((0,q/u.1) : Angles)

theorem basis_apply (u : Angles) (q : ℂ) (x : Angles) :
    basis u q x = x.1 • u + x.2 • ((0,q/u.1) : Angles) := rfl

def components (u : Angles) (q : ℂ) (x : Angles) : Angles :=
  (x.1/u.1,(x.2-(x.1/u.1)*u.2)*u.1/q)

theorem basis_components {u : Angles} {q : ℂ} (hu : u.1 ≠ 0) (hq : q ≠ 0) (x : Angles) :
    basis u q (components u q x) = x := by
  rw [basis_apply]
  ext1 <;> simp [components,div_mul_cancel₀ _ hu]
  field_simp
  ring

theorem basis_norm {u : Angles} {q : ℂ} {M : ℝ} (hm : 1 ≤ M) (bu : ‖u‖ ≤ M)
    (bq : ‖q‖ ≤ M) (iu : ‖u.1⁻¹‖ ≤ M) : ‖basis u q‖ ≤ 2*M^2 := by
  have m : 0 ≤ M := zero_le_one.trans hm
  have b : ‖((0,q/u.1) : Angles)‖ ≤ M^2 := by
    rw [Prod.norm_def,max_le_iff,norm_zero,div_eq_mul_inv,norm_mul,sq]
    exact ⟨by positivity,mul_le_mul bq iu (norm_nonneg _) m⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [basis_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,mul_comm (2*M^2),← mul_assoc, mul_comm ‖x‖ 2,mul_assoc,two_mul]
  exact add_le_add (mul_le_mul (norm_fst_le _) (bu.trans (by nlinarith)) (norm_nonneg _)
    (norm_nonneg _)) (mul_le_mul (norm_snd_le _) b (norm_nonneg _) (norm_nonneg _))

theorem components_norm {u : Angles} {q : ℂ} {M : ℝ} (hm : 1 ≤ M) (bu : ‖u‖ ≤ M)
    (iu : ‖u.1⁻¹‖ ≤ M) (iq : ‖q⁻¹‖ ≤ M) (x : Angles) :
    ‖components u q x‖ ≤ 2*M^4*‖x‖ := by
  have m : 0 ≤ M := zero_le_one.trans hm
  have b : ‖x.1/u.1‖ ≤ ‖x‖*M := by
    rw [div_eq_mul_inv,norm_mul]
    exact mul_le_mul (norm_fst_le _) iu (norm_nonneg _) (norm_nonneg _)
  have c : ‖x.2-x.1/u.1*u.2‖ ≤ ‖x‖+‖x‖*M*M := by
    refine (norm_sub_le _ _).trans (add_le_add (norm_snd_le _) ?_)
    rw [norm_mul]
    exact mul_le_mul b ((norm_snd_le _).trans bu) (norm_nonneg _) (by positivity)
  rw [components,Prod.norm_def,max_le_iff]
  constructor
  · refine b.trans ?_
    rw [mul_comm ‖x‖]
    exact mul_le_mul_of_nonneg_right (by nlinarith [le_self_pow₀ hm (by norm_num : (4:ℕ) ≠ 0)])
      (norm_nonneg _)
  · rw [div_eq_mul_inv _ q,norm_mul,norm_mul]
    refine (mul_le_mul (mul_le_mul c ((norm_fst_le _).trans bu) (norm_nonneg _)
      (by positivity)) iq (norm_nonneg _) (by positivity)).trans ?_
    have d : ‖x‖ ≤ ‖x‖*M*M := by nlinarith [mul_nonneg (norm_nonneg x) (show 0 ≤ M^2-1 by nlinarith)]
    nlinarith [mul_le_mul_of_nonneg_right d (sq_nonneg M)]

end PlasmaLean.Circular.Construction.Flow.RotationSeries
