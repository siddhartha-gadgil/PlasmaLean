/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyDiffShift

/-! # Supports and square integrals of the spatial derivatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

variable {f g : Space → ℝ}

theorem D_support (w : List (Fin 3)) (f : Space → ℝ) : tsupport (D w f) ⊆ tsupport f := by
  induction w with
  | nil => exact subset_rfl
  | cons a w ih =>
    exact (tsupport_comp_subset (g := fun L : Space →L[ℝ] ℝ => L (coordVec a))
      rfl _).trans ((tsupport_fderiv_subset ℝ).trans ih)

theorem D_compact (w : List (Fin 3)) (h : HasCompactSupport f) :
    HasCompactSupport (D w f) :=
  h.isCompact.of_isClosed_subset (isClosed_tsupport _) (D_support w f)

theorem compact_shift (h : HasCompactSupport f) (b : Space) :
    HasCompactSupport (fun x => f (x+b)) :=
  h.comp_homeomorph (Homeomorph.addRight b)

theorem compact_center (h : HasCompactSupport f) (d : ℝ) (a : Fin 3) :
    HasCompactSupport (centered d a f) := by
  rw [centered_eq]
  exact ((compact_shift h _).comp_left (g:=fun x => (2*d)⁻¹*x) (mul_zero _)).add
    ((compact_shift h _).comp_left (g:=fun x => -(2*d)⁻¹*x) (mul_zero _))

def mass (f : Space → ℝ) := ∫ x, f x ^ 2

theorem mass_nonneg (f : Space → ℝ) : 0 ≤ mass f :=
  integral_nonneg fun _ => sq_nonneg _

theorem mass_int (cf : Continuous f) (kf : HasCompactSupport f) :
    Integrable (fun x => f x ^ 2) := by
  simp only [sq]
  exact (cf.mul cf).integrable_of_hasCompactSupport kf.mul_left

theorem mass_shift (f : Space → ℝ) (b : Space) :
    mass (fun x => f (x+b)) = mass f :=
  integral_add_right_eq_self (fun x => f x ^ 2) b

theorem mass_add (cf : Continuous f) (kf : HasCompactSupport f)
    (cg : Continuous g) (kg : HasCompactSupport g) :
    mass (f+g) ≤ 2*(mass f + mass g) := by
  unfold mass
  rw [←integral_add (mass_int cf kf) (mass_int cg kg),←integral_const_mul]
  apply integral_mono (mass_int (cf.add cg) (kf.add kg))
    (((mass_int cf kf).add (mass_int cg kg)).const_mul _)
  intro x
  change (f x + g x)^2 ≤ 2*(f x^2 + g x^2)
  linarith only [sq_nonneg (f x - g x)]

theorem mass_mul (cf : Continuous f) (kf : HasCompactSupport f)
    (cg : Continuous g) {B : ℝ} (b : ∀ x, |g x| ≤ B) :
    mass (g*f) ≤ B^2 * mass f := by
  unfold mass
  rw [←integral_const_mul]
  apply integral_mono (mass_int (cg.mul cf) kf.mul_left) ((mass_int cf kf).const_mul _)
  intro x
  change (g x * f x)^2 ≤ B^2 * f x^2
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right ((sq_abs _).symm.trans_le
    (pow_le_pow_left₀ (abs_nonneg _) (b x) 2)) (sq_nonneg _)


end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
