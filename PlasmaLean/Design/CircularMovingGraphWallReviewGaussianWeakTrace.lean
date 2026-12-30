/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewGaussianRates

/-! # Half-order trace and vanishing derivative in negative half order -/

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

variable {d : ℝ} {χ : ℝ → ℝ} {g : Label}

def traceBill (χ : ℝ → ℝ) (a : FaceMode → ℂ) (t : ℝ) (k : FaceMode) :=
  halfWeight k * ‖coeff χ a t k - a k‖^2

def normalBill (χ : ℝ → ℝ) (a : FaceMode → ℂ) (t : ℝ) (k : FaceMode) :=
  (halfWeight k)⁻¹ * ‖t⁻¹ • (coeff χ a t k - a k)‖^2

theorem bills_small (a : FaceMode → ℂ) {t : ℝ} (w : χ t = 1) (k : FaceMode) :
    ‖traceBill χ a t k‖ ≤ bill a k ∧ ‖normalBill χ a t k‖ ≤ bill a k := by
  have q := zero_lt_one.trans_le (halfWeight_one k)
  unfold traceBill normalBill bill
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  constructor
  · rw [coeff_norm a w]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) (standard_small _).1) 2) q.le
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (coeff_first a w k).1 2)
    (inv_nonneg.mpr q.le)).trans_eq (by field_simp)

theorem bills_zero (z : Cut χ d) (a : FaceMode → ℂ) (k : FaceMode) :
    Tendsto (fun t => traceBill χ a t k) (𝓝 0) (𝓝 0) ∧
    Tendsto (fun t => normalBill χ a t k) (𝓝 0) (𝓝 0) := by
  constructor
  · have c : Continuous (fun t => traceBill χ a t k) := by
      have := z.regular.continuous
      unfold traceBill coeff multiplier
      fun_prop
    simpa [traceBill,coeff,multiplier,z.center.eq_of_nhds] using c.tendsto 0
  have l : Tendsto (fun t => ‖t⁻¹ • (coeff χ a t k - a k)‖) (𝓝 0) (𝓝 0) := by
    have c := ((continuous_id.abs.const_mul ((halfWeight k)^2)).mul_const ‖a k‖).tendsto (0:ℝ)
    simp only [id_eq,abs_zero,mul_zero,zero_mul] at c
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds c
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [z.center] with t ht
    exact (coeff_first a ht k).2
  simpa only [normalBill,zero_pow (by decide : 2 ≠ 0),mul_zero] using
    (l.pow 2).const_mul (halfWeight k)⁻¹

theorem Finite.trace (a : Finite g) (z : Cut χ d) :
    (∀ᶠ t in 𝓝 (0:ℝ), Summable (traceBill χ (loadCoeff g) t) ∧
      Summable (normalBill χ (loadCoeff g) t)) ∧
    Tendsto (discrepancy χ (loadCoeff g)) (𝓝 0) (𝓝 0) ∧
    Tendsto (quotient χ (loadCoeff g)) (𝓝 0) (𝓝 0) := by
  refine ⟨?_,?_,?_⟩
  · filter_upwards [z.center] with t ht
    exact ⟨a.2.of_norm_bounded fun k => (bills_small _ ht k).1,
      a.2.of_norm_bounded fun k => (bills_small _ ht k).2⟩
  · have m := tendsto_tsum_of_dominated_convergence (f := traceBill χ (loadCoeff g))
      (g := fun _ => 0) a.2 (fun k => (bills_zero z _ k).1)
      (z.center.mono fun _ w k => (bills_small _ w k).1)
    rw [tsum_zero] at m
    exact m
  have m := tendsto_tsum_of_dominated_convergence (f := normalBill χ (loadCoeff g))
    (g := fun _ => 0) a.2 (fun k => (bills_zero z _ k).2)
    (z.center.mono fun _ w k => (bills_small _ w k).2)
  rw [tsum_zero] at m
  exact m

end HalfAudit.Gaussian
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
