/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallMotionEnergy

/-! # Subtracting a transported magnetic reference field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}
  {Y X B : α → Space} {J : α → ℝ}

theorem magnetic_integrable
    (ib : Integrable (fun y => J y * ‖B y‖^2) ν)
    (ix : Integrable (fun y => J y * ‖X y‖^2) ν)
    (meas : AEStronglyMeasurable (fun y => J y * inner ℝ (B y) (X y)) ν) :
    Integrable (fun y => J y * inner ℝ (B y) (X y)) ν ∧
      Integrable (fun y => J y * ‖B y-X y‖^2) ν := by
  have cross : Integrable (fun y => J y * inner ℝ (B y) (X y)) ν := by
    apply (ib.norm.add ix.norm).mono' meas
    filter_upwards with y
    simp only [Pi.add_apply,norm_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖B y‖),
      abs_of_nonneg (sq_nonneg ‖X y‖),← mul_add]
    refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg _)
    nlinarith [sq_nonneg (‖B y‖ - ‖X y‖),sq_nonneg ‖B y‖,sq_nonneg ‖X y‖]
  refine ⟨cross,?_⟩
  apply ((ib.add ix).sub (cross.const_mul 2)).congr
  filter_upwards with y
  simp only [Pi.add_apply,Pi.sub_apply,norm_sub_sq_real]
  ring

theorem magnetic_subtraction
    (ib : Integrable (fun y => J y * ‖B y‖^2) ν)
    (ix : Integrable (fun y => J y * ‖X y‖^2) ν)
    (meas : AEStronglyMeasurable (fun y => J y * inner ℝ (B y) (X y)) ν)
    (pair : (∫ y, J y * inner ℝ (B y) (X y) ∂ν) = ∫ y, ‖Y y‖^2 ∂ν) :
    (∫ y, J y * ‖B y‖^2 ∂ν) - (∫ y, ‖Y y‖^2 ∂ν) =
      (∫ y, J y * ‖B y-X y‖^2 ∂ν) - ((∫ y, J y * ‖X y‖^2 ∂ν) - (∫ y, ‖Y y‖^2 ∂ν)) := by
  have cross := (magnetic_integrable ib ix meas).1
  have eq (y) : J y * ‖B y-X y‖^2 = J y * ‖B y‖^2 + J y * ‖X y‖^2 -
      2*(J y * inner ℝ (B y) (X y)) := by rw [norm_sub_sq_real]; ring
  simp_rw [eq]
  have both : Integrable (fun y => J y * ‖B y‖^2 + J y * ‖X y‖^2) ν := ib.add ix
  rw [integral_sub both (cross.const_mul 2),integral_add ib ix,integral_const_mul,pair]
  ring

end PlasmaLean.Circular.Construction.Flow.Persist
