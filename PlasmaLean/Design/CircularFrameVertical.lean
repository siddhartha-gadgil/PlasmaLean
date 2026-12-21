/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularFrameBasis
public import PlasmaLean.Design.CircularFrameNormal

/-! # Uniform vertical comparison for the moving basis -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open PlasmaLean.Circular.CoilControl.Newton Metric

@[simp] theorem basis_first (u : Angles) (q : ℂ) : basis u q (1,0) = u := by
  simp [basis_apply]

@[simp] theorem basis_second (u : Angles) (q : ℂ) : basis u q (0,1) = transverse u q := by
  simp [basis_apply,transverse]

theorem vertical_basis {w M : ℝ} {U : ℂ → Angles} {q : ℂ → ℂ} (pw : 0 < w) (hm : 1 ≤ M)
    (hu : ∀ z : ℂ, |z.im| < w → (U z).1 ≠ 0) (hq : ∀ z : ℂ, |z.im| < w → q z ≠ 0)
    (bu : ∀ z : ℂ, |z.im| < w → ‖U z‖ ≤ M) (bq : ∀ z : ℂ, |z.im| < w → ‖q z‖ ≤ M)
    (iu : ∀ z : ℂ, |z.im| < w → ‖(U z).1⁻¹‖ ≤ M) (iq : ∀ z : ℂ, |z.im| < w → ‖(q z)⁻¹‖ ≤ M) :
    Vertical (fun z => basis (U z) (q z)) w (M^4) := by
  constructor
  · intro t
    rw [basis_second]
    rfl
  intro t z hz
  have ht : |(t:ℂ).im| < w := by simpa using pw
  have inv : ‖(q t/(U t).1)⁻¹‖ ≤ M^2 := by
    rw [inv_div,div_eq_mul_inv,norm_mul,sq]
    exact mul_le_mul ((norm_fst_le _).trans (bu _ ht)) (iq _ ht) (norm_nonneg _) (zero_le_one.trans hm)
  have one : 1 ≤ M^2 * ‖q t/(U t).1‖ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right inv (norm_nonneg _))
    rw [← norm_mul,inv_mul_cancel₀ (div_ne_zero (hq _ ht) (hu _ ht)),norm_one]
  rw [basis_second,basis_second]
  refine (transverse_bound (bq _ hz) (iu _ hz)).trans ?_
  simpa only [transverse,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),mul_one,
    ← mul_assoc,← pow_add] using mul_le_mul_of_nonneg_left one (sq_nonneg M)

end PlasmaLean.Circular.Construction.Flow.RotationSeries
