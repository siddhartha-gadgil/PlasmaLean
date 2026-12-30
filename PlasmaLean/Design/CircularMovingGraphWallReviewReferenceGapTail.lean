/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewReferenceGapEstimate

/-! # Uniform smallness of the high Fourier tail at bounded half-order cost -/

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
namespace ReferenceGap
open WallL2
open scoped Classical ComplexConjugate
open Metric
open scoped ENNReal NNReal

open HalfAudit

theorem modes_above (R : ℝ) :
    ∃ S : Finset FaceMode, ∀ k ∉ modes S, R ≤ halfWeight k := by
  obtain ⟨n,hn⟩ := exists_nat_gt R
  let S : Finset FaceMode := Finset.Icc (-(n:ℤ),-(n:ℤ)) ((n:ℤ),(n:ℤ))
  refine ⟨S,?_⟩
  intro k h
  by_contra! w
  have b := w.trans hn
  have p := zero_le_one.trans (halfWeight_one k)
  have d := pow_le_pow_left₀ p b.le 2
  rw [show halfWeight k ^ 2 = 1+(k.1:ℝ)^2+(k.2:ℝ)^2 from Real.sq_sqrt (by positivity)] at d
  have u : |(k.1:ℝ)| ≤ n := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (k.2:ℝ)]) (by positivity)
  have v : |(k.2:ℝ)| ≤ n := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (k.1:ℝ)]) (by positivity)
  apply h
  apply subset_modes S
  apply Finset.mem_Icc.mpr
  have x : |k.1| ≤ (n:ℤ) := by exact_mod_cast u
  have y : |k.2| ≤ (n:ℤ) := by exact_mod_cast v
  exact ⟨⟨(abs_le.mp x).1,(abs_le.mp y).1⟩,⟨(abs_le.mp x).2,(abs_le.mp y).2⟩⟩

theorem finite_defect {R M : ℝ} {S : Finset FaceMode} {f : Label}
    (lo : ∀ k ∉ modes S, R ≤ halfWeight k) (s : Square f) (b : Estimate f M) :
    R * (mass f - mass (approx f S)) ≤ (2*π)^2 * M := by
  have lim := (tendsto_const_nhds (x := mass f)).sub (approx_limit s)
  rw [sub_zero] at lim
  simp_rw [mass_error _ s,sub_sub_cancel] at lim
  apply le_of_tendsto (((lim.sub_const _).const_mul _))
  filter_upwards [eventually_ge_atTop S] with T h
  rw [mass_approx,mass_approx,← mul_sub,← Finset.sum_sdiff_eq_sub (modes_mono h),mul_left_comm,
    Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine le_trans (Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
    (lo k (Finset.mem_sdiff.mp hk).2) (sq_nonneg _)) ?_
  exact (b.summable.sum_le_tsum _ (fun k _ => mul_nonneg
    (zero_le_one.trans (halfWeight_one k)) (sq_nonneg _))).trans b.bound

theorem tail (M : ℝ) {ε : ℝ} (p : 0 < ε) :
    ∃ S : Finset FaceMode, ∀ f, Square f → Estimate f M →
      mass f - mass (approx f S) < ε := by
  let R := ((2*π)^2 * |M| + 1) / ε
  have pr : 0 < R := by unfold R; positivity
  obtain ⟨S,lo⟩ := modes_above R
  refine ⟨S,?_⟩
  intro f s b
  apply lt_of_mul_lt_mul_left _ pr.le
  apply (finite_defect lo s b).trans_lt
  rw [show R * ε = (2*π)^2 * |M| + 1 from div_mul_cancel₀ _ p.ne']
  exact (mul_le_mul_of_nonneg_left (le_abs_self M) (sq_nonneg _)).trans_lt (lt_add_one _)

end ReferenceGap
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
