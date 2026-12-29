/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditHalfFourier

/-! # Integer order bounds for products with trigonometric polynomials -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.HalfAudit
open WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {f w r s : Label} {U V : Plane → Plane} {E M : ℝ}

/-- The real-part convention gives an inequality even for nonsymmetric data. -/
theorem real_mass (S : Finset FaceMode) (a : Mode) :
    mass (RealPoly S a) ≤ (2*π)^2 * zeroth S a := by
  have h := cell_face_parseval S a
  have c := facePoly_cont S a
  rw [cell_eq (by fun_prop)] at h
  refine le_trans ?_ h.le
  exact integral_mono (cell_integrable (by fun_prop)) (cell_integrable (by fun_prop))
    fun q => le_add_of_nonneg_right (sq_nonneg _)

theorem derivative_mass (S : Finset FaceMode) (a : Mode) (d : Plane)
    (g : FaceMode → ℤ) (e : ∀ a q, fderiv ℝ (facePoly S a) q d =
      facePoly S (fun k => Complex.I * (g k : ℂ) * a k) q) :
    mass (fun q => fderiv ℝ (RealPoly S a) q d) ≤
    (2*π)^2 * ∑ k ∈ S, (g k : ℝ)^2 * ‖a k‖^2 := by
  let b := fun k => Complex.I * (g k : ℂ) * a k
  have eq : (fun q => fderiv ℝ (RealPoly S a) q d) = RealPoly S b := by
    funext q
    change fderiv ℝ (fun z => (facePoly S a z).re) q d = _
    rw [facePoly_real_fderiv,e]
    rfl
  rw [eq]
  simpa [zeroth,b,norm_mul,mul_pow] using real_mass S b

/-- Uniform bounds on multipliers are needed on the fundamental cell only. -/
def Bound (r : Label) (M : ℝ) :=
  ∀ q ∈ angularCell, ‖r q‖ ≤ M ∧ ‖fderiv ℝ r q‖ ≤ M

def C1 (r : Label) (M : ℝ) := ContDiff ℝ 1 r ∧ Periodic r ∧ Bound r M

theorem mul_mass (cr : Continuous r) (cw : Continuous w)
    (br : ∀ q ∈ angularCell, ‖r q‖ ≤ M) :
    mass (r*w) ≤ M^2 * mass w := by
  unfold mass
  rw [← integral_const_mul]
  refine integral_mono_ae (cell_integrable ((cr.mul cw).pow 2))
    (cell_integrable (continuous_const.mul (cw.pow 2))) ?_
  filter_upwards [ae_cell] with q h
  rw [Pi.mul_apply,mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr
    ((br q h).trans (le_abs_self _))) (sq_nonneg _)

theorem product_derivative (cr : ContDiff ℝ 1 r) (cw : ContDiff ℝ 1 w)
    (b : Bound r M) {d : Plane} (hd : ‖d‖ ≤ 1) :
    mass (fun q => fderiv ℝ (r*w) q d) ≤
      2 * M^2 * (mass (fun q => fderiv ℝ w q d) + mass w) := by
  have c := (cw.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := d))
  have cx := ((cr.mul cw).continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := d))
  unfold mass
  have q : Continuous (fun q => (fderiv ℝ w q d)^2) := c.pow 2
  have t : Continuous (fun q => w q ^ 2) := cw.continuous.pow 2
  rw [← integral_add (cell_integrable q) (cell_integrable t),
    ← integral_const_mul]
  refine integral_mono_ae (cell_integrable (cx.pow 2))
    (cell_integrable (continuous_const.mul ((c.pow 2).add (cw.continuous.pow 2)))) ?_
  filter_upwards [ae_cell] with q h
  have u : ‖fderiv ℝ r q d‖ ≤ M := ((fderiv ℝ r q).le_opNorm d).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hd).trans (b q h).2)
  have a : r q ^ 2 ≤ M ^ 2 := sq_le_sq.mpr ((b q h).1.trans (le_abs_self _))
  have l : fderiv ℝ r q d ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (u.trans (le_abs_self _))
  rw [fderiv_mul (cr.differentiable one_ne_zero q) (cw.differentiable one_ne_zero q),
    add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  nlinarith only [mul_le_mul_of_nonneg_right a (sq_nonneg (fderiv ℝ w q d)),
    mul_le_mul_of_nonneg_right l (sq_nonneg (w q)),
    sq_nonneg (r q * fderiv ℝ w q d - w q * fderiv ℝ r q d)]

end Persist.GraphMetric.HalfAudit
end PlasmaLean.Circular.Construction.Flow
