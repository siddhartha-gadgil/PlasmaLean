/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewGaussianComplete

/-! # Pointwise meaning of the half-order lift off the face -/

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
namespace HalfAudit.Gaussian
open Metric
open scoped ENNReal NNReal

variable {g : Label} {r t : ℝ}

private theorem damp (r : ℝ) {t : ℝ} (p : t ≠ 0) :
    gauss (r*t) * r^4 ≤ 2 / t^4 := by
  have h := Real.pow_div_factorial_le_exp ((r*t)^2) (sq_nonneg _) 2
  norm_num at h
  rw [gauss,Real.exp_neg]
  have t4 : 0 < t^4 := by positivity
  rw [le_div_iff₀ t4,inv_mul_eq_div,div_mul_eq_mul_div,div_le_iff₀ (Real.exp_pos _)]
  rw [mul_pow] at h ⊢
  linarith only [h]

theorem Finite.coeff (h : Finite g) (k : FaceMode) :
    ‖loadCoeff g k‖ ≤ √(halfCost (loadCoeff g)) := by
  apply Real.le_sqrt_of_sq_le
  refine le_trans ?_ (h.2.le_tsum k (fun j _ => bill_nonneg _ j))
  exact le_mul_of_one_le_left (sq_nonneg _) (halfWeight_one _)

theorem Finite.away (h : Finite g) {p : BoxPoint} (s : p.1 ≠ 0) :
    Summable (fun k => mode (loadCoeff g) k p) := by
  apply (tail_summable.mul_left (√(halfCost (loadCoeff g)) * (16*(2/p.1^4)))).of_norm_bounded
  intro k
  have z : 0 ≤ gauss (halfWeight k * p.1) := (Real.exp_pos _).le
  change ‖loadCoeff g k • (gauss (halfWeight k * p.1) • faceWave k p.2)‖ ≤ _
  rw [norm_smul,norm_smul,faceWave_norm,mul_one,Real.norm_of_nonneg z,mul_assoc]
  apply mul_le_mul (h.coeff k) _ z (Real.sqrt_nonneg _)
  have r := Frequency.one_le k 0
  rw [← div_eq_mul_one_div,le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans r) (WallLinear.Audit.radius_le k) 4) z).trans
  rw [mul_pow]
  linarith only [damp (halfWeight k) s]

theorem truncated_raw (g : Label) (S : Finset FaceMode) (p : BoxPoint) :
    raw (loadCoeff (WallL2.approx g S)) p = block (WallL2.modes S) (loadCoeff g) p := by
  rw [raw,tsum_eq_sum (s := WallL2.modes S) (fun k hk =>
    by simp [mode,WallL2.coeff_approx,hk])]
  exact Finset.sum_congr rfl fun k hk => by simp [mode,WallL2.coeff_approx,hk]

theorem Finite.limit_off (h : Finite g) (i : CurvedFace) (d : ℝ) (χ : ℝ → ℝ)
    {x : Space} (hx : x ∉ range i.toTestFace.map) :
    Tendsto (fun S => lift i d χ g S x) atTop
      (𝓝 (extend i d χ (loadCoeff g) x)) := by
  unfold lift extend transplant
  by_cases e : ∃ p : BoxPoint, |p.1| < 2*d ∧ i.tube p = x
  · simp only [dite_eq_left e,collar,truncated_raw]
    have n : e.choose.1 ≠ 0 := by
      intro z
      apply hx
      refine ⟨e.choose.2,Eq.trans ?_ e.choose_spec.2⟩
      rw [CurvedFace.tube,CurvedFace.ray,z,zero_smul,add_zero]
    have m : Tendsto (fun S => block (WallL2.modes S) (loadCoeff g) e.choose) atTop
        (𝓝 (raw (loadCoeff g) e.choose)) := (h.away n).hasSum.comp WallL2.modes_top
    exact ((Complex.reCLM.continuous.tendsto _).comp m).const_mul _
  simp only [dite_eq_right e]
  exact tendsto_const_nhds

end HalfAudit.Gaussian
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
