/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTransverseTest

/-! # Energy remaining after subtraction of the linear response -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}

open Fields Forms Contract
open scoped RealInnerProductSpace


variable {K B X Y O : ℝ × ℝ → Space} {w : ℝ × ℝ → ℝ} {m a b t ι : ℝ}


variable {β : ℝ × ℝ → ℝ} {M : ℝ}

def responseDensity (w : ℝ × ℝ → ℝ) (O B X : ℝ × ℝ → Space) (t : ℝ) (q : ℝ × ℝ) :=
  w q * ‖O q - B q - t • X q‖^2

theorem Cancels.response_bound (test : Cancels K B X w β)
    (cw : Continuous w) (wp : ∀ q, 0 ≤ w q)
    (cb : Continuous β) (bd : ∀ q, |β q| ≤ M)
    (seed : ClosedLift K B (4*π)) (x : ClosedLift K X a)
    (cx : Continuous X) (dot : ∀ q, ⟪X q,B q⟫ = 1)
    (o : ClosedLift K O m) (ie : Integrable (energyDensity w O B) angleCell)
    (law : ∀ᵐ q ∂angleCell, ‖O q‖^2 - ‖B q‖^2 = 2*t) (ht : 0 ≤ t) :
    Integrable (responseDensity w O B X t) angleCell ∧
    (∫ q, responseDensity w O B X t q ∂angleCell) ≤
      (1+t*M)*traceEnergy w O B - t^2*(∫ q, w q*‖X q‖^2 ∂angleCell) := by
  obtain ⟨io,eo⟩ := test o
  obtain ⟨ib,eb⟩ := test seed
  obtain ⟨ix,ex⟩ := test x
  let N := fun q => transverse w β X B O q -
    (transverse w β X B B q + t*transverse w β X B X q)
  have i : Integrable (fun q => transverse w β X B B q + t*transverse w β X B X q)
      angleCell := ib.add (ix.const_mul t)
  have iN : Integrable N angleCell := io.sub i
  have z : (∫ q, N q ∂angleCell) = 0 := by
    unfold N
    rw [integral_sub io i,integral_add ib (ix.const_mul t),integral_const_mul,eo,eb,ex]
    ring
  let A := fun q => (1+t*β q)*energyDensity w O B q
  let E := fun q => w q*‖X q‖^2
  have id : responseDensity w O B X t =ᵐ[angleCell] fun q => A q - t^2*E q - 2*t*N q := by
    filter_upwards [law] with q e
    unfold responseDensity A E N transverse energyDensity
    rw [norm_sub_sq_real,norm_sub_sq_real,inner_sub_left,real_inner_smul_right,real_inner_smul_right,
      norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq,dot]
    linear_combination -t * β q * w q * e
  have iE : Integrable E angleCell := continuous_cell (cw.mul (cx.norm.pow 2))
  have iA : Integrable A angleCell := by
    refine ie.bdd_mul (c := 1+t*M)
      (continuous_const.add (continuous_const.mul cb)).aestronglyMeasurable ?_
    refine Eventually.of_forall fun q => ?_
    exact (norm_add_le (1:ℝ) (t*β q)).trans (by
      rw [norm_one,norm_mul,Real.norm_of_nonneg ht,Real.norm_eq_abs]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (bd q) ht) _)
  have iD : Integrable (fun q => A q - t^2*E q) angleCell := iA.sub (iE.const_mul _)
  refine ⟨(iD.sub (iN.const_mul (2*t))).congr id.symm,?_⟩
  rw [integral_congr_ae id,integral_sub iD (iN.const_mul _),integral_const_mul,z,
    mul_zero,sub_zero,integral_sub iA (iE.const_mul _),integral_const_mul]
  apply sub_le_sub _ (le_refl _)
  rw [traceEnergy,← integral_const_mul]
  apply integral_mono iA (ie.const_mul _)
  intro q
  exact mul_le_mul_of_nonneg_right (add_le_add_right (mul_le_mul_of_nonneg_left
    (le_trans (le_abs_self _) (bd q)) ht) _) (mul_nonneg (wp q) (sq_nonneg _))

end PlasmaLean.Circular.Construction.Flow
