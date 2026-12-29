/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressTime

/-! # Exact comparison with the reference Fourier half norm -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Stress
open Audit


variable {i : CurvedFace} {h : Label} {a : Heights}

/-- The measured Fourier coordinate of a physical scalar. -/
theorem square (i : CurvedFace) (f : Label) (k : FaceMode) :
    ‖WallLinear.coefficients i f k‖^2 = R k 0 * ‖loadCoeff (WallL2.weighted i f) k‖^2 := by
  have e : areaSpeed i f = WallL2.weighted i f := by
    funext z
    simp [areaSpeed,WallL2.weighted,WallL2.weight]
    ring
  rw [WallLinear.coefficients,e,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (zero_le_one.trans (Frequency.one_le k 0))]

/-- Every half-order datum has a unique sequence of measured height coordinates. -/
theorem coordinates (c : WallL2.Half i h) : ∃! a, Reads i h a := by
  have t : Memℓp (WallLinear.coefficients i h) 2 := by
    apply (memℓp_gen_iff (by norm_num : 0 < (2:ENNReal).toReal)).mpr
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,square]
    apply (c.mul_left 2).of_nonneg_of_le
      (fun k => mul_nonneg (zero_le_one.trans (Frequency.one_le k 0)) (sq_nonneg _))
    intro k
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (radius_le k) (sq_nonneg _)
  exact ⟨⟨_,t⟩,fun _ => rfl,fun _ b => b.unique (fun _ => rfl)⟩

/-- Recover the exact norm used in the wall estimates from the coefficient
description. -/
theorem Reads.norm (r : Reads i h a) :
    WallL2.Half i h ∧ i.loadHalf h ≤ ‖a‖^2 ∧ ‖a‖^2 ≤ 2*i.loadHalf h := by
  have t := lp.hasSum_norm (by norm_num : 0 < (2:ENNReal).toReal) a
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,r _,square] at t
  have p : WallL2.Half i h := t.summable.of_nonneg_of_le
    (fun k => mul_nonneg (zero_le_one.trans (halfWeight_one k)) (sq_nonneg _))
    (fun k => mul_le_mul_of_nonneg_right (WallL2.weight_bound k) (sq_nonneg _))
  rw [WallL2.cost,← t.tsum_eq,← tsum_mul_left]
  refine ⟨p,p.tsum_le_tsum (fun j => mul_le_mul_of_nonneg_right (WallL2.weight_bound j)
    (sq_nonneg _)) t.summable,t.summable.tsum_le_tsum ?_ (p.mul_left 2)⟩
  intro k
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (radius_le k) (sq_nonneg _)

/-- Explicit order minus one-half bound for any of the four pressure actions
obtained by time testing. -/
theorem dual_bound (P : Heights →L[ℝ] ℝ) (r : Reads i h a) :
    |P a|^2 ≤ 2 * ‖P‖^2 * i.loadHalf h := by
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ (‖P‖ * ‖a‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (P.le_opNorm _) _
    _ = ‖P‖^2 * ‖a‖^2 := mul_pow _ _ _
    _ ≤ ‖P‖^2 * (2*i.loadHalf h) := mul_le_mul_of_nonneg_left r.norm.2.2 (sq_nonneg _)
    _ = _ := by ring

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
