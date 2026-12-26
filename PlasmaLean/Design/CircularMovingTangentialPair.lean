/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTangentialBootstrap
public import PlasmaLean.Design.CircularMovingSpectralDecay

/-! # Pairing a tangential trace with arbitrary smooth scalar tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter

open Topology Metric

open CurvedFace

open CoilControl.SmoothBoundary

open scoped ContDiff


open Frequency CoilControl PhaseData


open scoped RealInnerProductSpace

namespace Frequency

variable {U : Set Space} {r : potentials → Label}

private theorem real_pair_limit (x : ScalarModes) {f : Label} (cf : Continuous f) :
    Tendsto (fun n => ∑ k ∈ square n, amplitude 5 x k * realLoad f k)
      atTop (𝓝 (∫ q, synthesis 5 x q * f q ∂cellMeasure)) := by
  let Y := fun n => realPoly (square n) (amplitude 5 x)
  have cy (n) : Continuous (Y n) :=
    Complex.continuous_re.comp (facePoly_cont _ _)
  have cofinal : Tendsto square atTop atTop := square_mono.tendsto_atTop_finset mem_square
  have h (q) : Tendsto (fun n => Y n q) atTop (𝓝 (synthesis 5 x q)) :=
    Complex.continuous_re.continuousAt.tendsto.comp
      ((harmonicTerm_sum (s := 5) (by norm_num) x q).hasSum.comp cofinal)
  let m := fun k => 2 * ‖x‖ * (1 / R k 0 ^ 4)
  have sm : Summable m := tail_summable.mul_left _
  have bd (n q) : ‖Y n q‖ ≤ ∑' k, m k := by
    rw [Real.norm_eq_abs]
    apply (Complex.abs_re_le_norm _).trans
    apply (norm_sum_le _ _).trans
    exact (Finset.sum_le_sum (fun k _ => harmonicTerm_bound (s := 5) (by norm_num) x k q)).trans
      (sm.sum_le_tsum _ fun k _ => by positivity)
  have e (n) : (∑ k ∈ square n, amplitude 5 x k * realLoad f k) =
      ∫ q, Y n q * f q ∂cellMeasure := by
    rw [← realLoad_cell (square_symm n) _ cf]
    exact cell_eq ((cy n).mul cf)
  simp_rw [e]
  apply tendsto_integral_of_dominated_convergence (fun q => (∑' k, m k) * ‖f q‖)
    (fun n => ((cy n).mul cf).aestronglyMeasurable)
    (cell_integrable (continuous_const.mul cf.norm))
  · intro n
    filter_upwards with q
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_right (bd n q) (norm_nonneg _)
  filter_upwards with q using (h q).mul tendsto_const_nhds

private theorem TangentialTrace.bound_coeff (T : TangentialTrace U r) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k, ‖T.coeff k‖ ≤ M * R k 0 := by
  obtain ⟨C,p,b⟩ := T.bound
  refine ⟨√C,by positivity,fun k => ?_⟩
  have l := one_le k 0
  have pk := zero_lt_one.trans_le l
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have a := b v {k}
  rw [Finset.sum_singleton,div_le_iff₀ pk] at a
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.norm_eq_abs,sq_abs,mul_pow,mul_pow,Real.sq_sqrt p,mul_right_comm C]
  exact a.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ l (by norm_num)) (by positivity))

private theorem summable_series {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : FaceMode → E) {M : ℝ} (b : ∀ k, ‖T k‖ ≤ M * R k 0)
    (x : ScalarModes) : Summable (fun k => amplitude 5 x k • T k) := by
  apply (tail_summable.mul_left (‖x‖ * M)).of_norm_bounded
  intro k
  have pk := zero_lt_one.trans_le (one_le k 0)
  change ‖(x k / R k 0 ^ 5) • T k‖ ≤ _
  rw [norm_smul,norm_div,norm_pow,Real.norm_eq_abs (R k 0),abs_of_pos pk]
  apply (mul_le_mul (div_le_div_of_nonneg_right (lp.norm_apply_le_norm (by norm_num) x k)
    (by positivity)) (b k) (norm_nonneg _) (by positivity)).trans
  exact le_of_eq (by field_simp)

/-- Continuous extension of the signed coefficient pairing to smooth periodic
tests. It agrees with the ordinary surface integral whenever the trace has a
continuous representative. -/
theorem TangentialTrace.smooth_pair (T : TangentialTrace U r)
    {h : Label} (ch : ContDiff ℝ ∞ h) (ph : Periodic h) :
    ∃ L : gradientSpace U →L[ℝ] ℝ, ∀ (v : gradientSpace U) (f : Label),
      Continuous f → (∀ k, T.coeff k v = realLoad f k) →
      L v = ∫ q, h q * f q ∂cellMeasure := by
  obtain ⟨x,rfl⟩ := synthesis_inversion (s := 5) (by norm_num) ch.continuous ph
    (realLoad_summable 5 ch ph)
  obtain ⟨M,_,b⟩ := T.bound_coeff
  let F := fun k => amplitude 5 x k • T.coeff k
  have sm : Summable F := summable_series T.coeff b x
  refine ⟨∑' k, F k,fun v f cf eq => ?_⟩
  have m := (ContinuousLinearMap.apply ℝ ℝ v).hasSum sm.hasSum
  have lim := m.comp (show Tendsto square atTop atTop from square_mono.tendsto_atTop_finset mem_square)
  simp only [ContinuousLinearMap.apply_apply,F,smul_apply,eq,smul_eq_mul] at lim
  exact tendsto_nhds_unique lim (real_pair_limit x cf)

end Frequency
end Persist
end PlasmaLean.Circular.Construction.Flow
