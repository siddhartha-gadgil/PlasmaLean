/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditHalfFlux
public import PlasmaLean.Design.CircularMovingGraphWallFiniteLiftDerivative
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditTruncation

/-! # Small C¹ remainder after truncating a smooth periodic test -/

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

open FiniteLift

private theorem residual {w : Label} (c : ContDiff ℝ ∞ w) (p : Periodic w)
    (S : Finset FaceMode) :
    ContDiff ℝ ∞ (w - approx w S) ∧ Periodic (w - approx w S) := by
  refine ⟨c.sub (facePoly_real_smooth _ _),?_⟩
  have e := periodic S w
  constructor <;> intro x y <;> simp [p.first,p.second,e.first,e.second]

private theorem tail (u : FiniteLift.Regular w) (S : Finset FaceMode)
    (v : FiniteLift.Regular (w - approx w S)) :
    FiniteLift.size 1 (w - approx w S) =
      FiniteLift.size 1 w - ∑ k ∈ modes S, R k 0 ^ 1 * ‖loadCoeff w k‖ := by
  have e := (u.summable (by norm_num : 1 ≤ 7)).sum_add_tsum_subtype_compl (modes S)
  have d := (v.summable (by norm_num : 1 ≤ 7)).sum_add_tsum_subtype_compl (modes S)
  have z (k) := coeff_sub (mem u.continuous 2) (square_approx w S) k
  have inside : ∑ k ∈ modes S, R k 0 ^ 1 * ‖loadCoeff (w - approx w S) k‖ = 0 := by
    exact Finset.sum_eq_zero fun k hk => by simp [z,coeff_approx,hk]
  rw [inside,zero_add] at d
  unfold FiniteLift.size
  rw [←d,←e,add_sub_cancel_left]
  exact tsum_congr fun k => by simp [z,coeff_approx,k.property]

theorem truncate (c : ContDiff ℝ ∞ w) (p : Periodic w) :
    ∃ S : Finset FaceMode, ContDiff ℝ ∞ (w - approx w S) ∧ Periodic (w - approx w S) ∧
      Bound (w - approx w S) √(halfCost (loadCoeff w)) ∧
      modeMass (modes S) (loadCoeff w) ≤ 2 * halfCost (loadCoeff w) := by
  have sm := c1_summable (c.of_le (by simp)) p
  have nn (k) := mul_nonneg (zero_le_one.trans (halfWeight_one k)) (sq_nonneg ‖loadCoeff w k‖)
  have b (S) : modeMass (modes S) (loadCoeff w) ≤ 2 * halfCost (loadCoeff w) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sm.sum_le_tsum (modes S) (fun k _ => nn k))
      (by norm_num : (0:ℝ) ≤ 2))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => (mul_le_mul_of_nonneg_right
      (WallLinear.Audit.radius_le k) (sq_nonneg _)).trans_eq (by ring)
  have u := regular_of_smooth c p
  have choice : ∃ S, FiniteLift.size 1 (w - approx w S) ≤ √(halfCost (loadCoeff w)) := by
    rcases (show 0 ≤ halfCost (loadCoeff w) from tsum_nonneg nn).eq_or_lt with e|e
    · have zero (k) : loadCoeff w k = 0 := by
        have l := (sm.le_tsum k (fun j _ => nn j)).trans e.ge
        have m := nonpos_of_mul_nonpos_right l (zero_lt_one.trans_le (halfWeight_one k))
        exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero (le_antisymm m (sq_nonneg _)))
      refine ⟨∅,?_⟩
      simp [FiniteLift.size,coeff_sub (mem c.continuous 2) (square_approx w _),coeff_approx,zero]
    have lim := (tendsto_const_nhds (x := FiniteLift.size 1 w)).sub
      ((u.summable (by norm_num : 1 ≤ 7)).hasSum.comp modes_top)
    have z : Tendsto (fun S => FiniteLift.size 1 (w - approx w S)) atTop (𝓝 0) := by
      have he : FiniteLift.size 1 w - ∑' k, R k 0 ^ 1 * ‖loadCoeff w k‖ = 0 := sub_self _
      rw [he] at lim
      exact lim.congr' (Eventually.of_forall fun S =>
        (tail u S (regular_of_smooth (residual c p S).1 (residual c p S).2)).symm)
    exact (z.eventually (ge_mem_nhds (Real.sqrt_pos.mpr e))).exists
  obtain ⟨S,h⟩ := choice
  obtain ⟨ca,pa⟩ := residual c p S
  have v := regular_of_smooth ca pa
  exact ⟨S,ca,pa,fun q _ => ⟨(v.value q).trans h,(v.derivative q).trans h⟩,b S⟩

end Persist.GraphMetric.HalfAudit
end PlasmaLean.Circular.Construction.Flow
