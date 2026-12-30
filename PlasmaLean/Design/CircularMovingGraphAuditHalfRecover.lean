/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditHalfTests

/-! # Directional recovery with an explicit zeroth-order remainder -/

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

/-- The term in which the derivative falls on the inverse coefficient. -/
def error (f r w : Label) (U : Plane → Plane) :=
  ∫ q, f q * w q * fderiv ℝ r q (U q) ∂cellMeasure

theorem recover (h : Square f) (cu : Continuous U) (cv : Continuous V)
    (cr : ContDiff ℝ 1 r) (cs : ContDiff ℝ 1 s) (cw : ContDiff ℝ 1 w)
    {d : Plane} (eq : ∀ q, r q • U q + s q • V q = d) :
    WallL2.response (fun _ => d) f w =
    WallL2.response U f (r*w) + WallL2.response V f (s*w) -
      error f r w U - error f s w V := by
  have a := mul_mem h ((cw.continuous_fderiv one_ne_zero).clm_apply cu)
  have b := mul_mem h ((cw.continuous_fderiv one_ne_zero).clm_apply cv)
  rw [response_mul h cu cr cw,response_mul h cv cs cw]
  unfold error WallL2.response
  rw [add_add_add_comm,add_sub_assoc,add_sub_cancel_left,add_sub_cancel_right,
    ← integral_add (mul_int a cr.continuous) (mul_int b cs.continuous)]
  apply integral_congr_ae
  filter_upwards with q
  have e := congrArg (fderiv ℝ w q) (eq q)
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at e
  rw [← e]
  ring

theorem cauchy (h : Square f) (k : Square w) :
    (∫ q, f q * w q ∂cellMeasure)^2 ≤ mass f * mass w := by
  rw [← WallL2.pairing h k,← WallL2.norm_sq h,← WallL2.norm_sq k,← mul_pow]
  exact sq_le_sq.mpr ((abs_real_inner_le_norm _ _).trans (le_abs_self _))

theorem poly_le (S : Finset FaceMode) (a : Mode) :
    zeroth S a ≤ modeMass S a :=
  Finset.sum_le_sum fun k _ =>
    le_mul_of_one_le_left (sq_nonneg _) (Frequency.one_le k 0)

theorem error_bound {B : ℝ} (h : Square f) (cu : Continuous U)
    (bu : ∀ q, ‖U q‖ ≤ B) (cr : C1 r M) (S : Finset FaceMode) (a : Mode) :
    error f r (RealPoly S a) U ^ 2 ≤
      mass f * ((M*B)^2 * ((2*π)^2 * modeMass S a)) := by
  let b := fun q => fderiv ℝ r q (U q)
  let w := RealPoly S a
  have cb : Continuous b := (cr.1.continuous_fderiv one_ne_zero).clm_apply cu
  have cw : Continuous w := (facePoly_real_smooth S a (n:=1)).continuous
  have bd : ∀ q ∈ angularCell, ‖b q‖ ≤ M * B := by
    intro q hq
    exact ((fderiv ℝ r q).le_opNorm _).trans (mul_le_mul (cr.2.2 q hq).2
      (bu q) (norm_nonneg _) ((norm_nonneg _).trans (cr.2.2 q hq).2))
  have eq : error f r w U = ∫ q, f q * (b*w) q ∂cellMeasure := by
    unfold error
    apply integral_congr_ae
    filter_upwards with q
    rw [Pi.mul_apply]
    unfold b
    ring
  rw [eq]
  exact (cauchy h (mem (cb.mul cw) 2)).trans (mul_le_mul_of_nonneg_left
    ((mul_mass cb cw bd).trans (mul_le_mul_of_nonneg_left
      ((real_mass S a).trans (mul_le_mul_of_nonneg_left (poly_le S a) (sq_nonneg _)))
      (sq_nonneg _))) (mass_nonneg _))

end Persist.GraphMetric.HalfAudit
end PlasmaLean.Circular.Construction.Flow
