/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditHalfPolynomial

/-! # Uniform L² and H¹ bounds before interpolation -/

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

def output (S : Finset FaceMode) (r : Label) (a : Mode) := loadCoeff (r * RealPoly S a)

theorem per_product (pr : Periodic r) (pw : Periodic w) : Periodic (r*w) := by
  constructor <;> intro x y <;> simp [pr.first,pr.second,pw.first,pw.second]

theorem zero_bound (cr : C1 r M) (S T : Finset FaceMode) (a : Mode) :
    zeroth T (output S r a) ≤ 5*M^2 * zeroth S a := by
  have cw : Continuous (RealPoly S a) := (facePoly_real_smooth S a (n:=1)).continuous
  have e := (bessel (mem (cr.1.continuous.mul cw) 2) T).trans
    ((mul_mass cr.1.continuous cw (fun q h => (cr.2.2 q h).1)).trans
      (mul_le_mul_of_nonneg_left (real_mass S a) (sq_nonneg _)))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos two_pi_pos)
  refine e.trans ?_
  have m : 0 ≤ zeroth S a := Finset.sum_nonneg fun k _ => sq_nonneg _
  nlinarith only [mul_nonneg (sq_nonneg M) (mul_nonneg (sq_nonneg (2*π)) m)]

theorem one_bound (cr : C1 r M) (S T : Finset FaceMode) (a : Mode) :
    first T (output S r a) ≤ 5*M^2 * first S a := by
  let w := RealPoly S a
  have cw : ContDiff ℝ 1 w := facePoly_real_smooth S a
  have pw : Periodic w := facePoly_real_periodic S a
  have low := mul_mass cr.1.continuous cw.continuous (fun q h => (cr.2.2 q h).1)
  have x := product_derivative cr.1 cw cr.2.2 (d := (1,0)) (by simp [Prod.norm_def])
  have y := product_derivative cr.1 cw cr.2.2 (d := (0,1)) (by simp [Prod.norm_def])
  have e : mass w + mass (fun q => fderiv ℝ w q (1,0)) +
      mass (fun q => fderiv ℝ w q (0,1)) ≤ (2*π)^2 * first S a := by
    rw [first_eq,mul_add,mul_add]
    exact add_le_add (add_le_add (real_mass S a)
      (derivative_mass S a _ _ (facePoly_fst S))) (derivative_mass S a _ _ (facePoly_snd S))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos two_pi_pos)
  refine (first_bessel (cr.1.mul cw) (per_product cr.2.1 pw) T).trans
    ((add_le_add (add_le_add low x) y).trans ?_)
  rw [mul_left_comm ((2*π)^2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 5*M^2))
  nlinarith only [mul_nonneg (sq_nonneg M)
    (mass_nonneg (fun q => fderiv ℝ w q (1,0))),mul_nonneg (sq_nonneg M)
    (mass_nonneg (fun q => fderiv ℝ w q (0,1)))]

end Persist.GraphMetric.HalfAudit
end PlasmaLean.Circular.Construction.Flow
