/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallClosePhysical
public import PlasmaLean.Design.CircularMovingGraphWallFamily

/-! # Closability of the fixed-wall perturbation operator -/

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
namespace WallClose

theorem potential_bound (i : CurvedFace) {J : Label} (cj : Continuous J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Label, ContDiff ℝ 1 f → Periodic f →
      |Load.potential J f| ≤ C*i.loadHalf f := by
  let a := fun q => i.area q * i.speed q
  have c : Continuous a := (jac_cont i.toClockFace).mul i.an.continuous
  have p (q) : 0 < a q :=
    mul_pos (jac_positive i.toClockFace q) (i.pos.trans_le (i.le q))
  have cp : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M,b⟩ := cp.exists_bound_of_continuousOn
    (cj.div (c.pow 2) (fun q => (sq_pos_of_pos (p q)).ne')).continuousOn
  refine ⟨|M| *(2*π)^2*2,by positivity,?_⟩
  intro f cf pf
  let w := fun q => i.area q * f q * i.speed q
  have cw : Continuous w := ((jac_cont i.toClockFace).mul cf.continuous).mul i.an.continuous
  have mass : Load.traceMass w ≤ 2*i.loadHalf f := by
    apply le_of_tendsto (Load.trace_sum cw)
    filter_upwards with S
    refine le_trans ?_ ((i.loadFourier cf pf).1 S)
    exact Finset.sum_le_sum fun k _ =>
      le_mul_of_one_le_left (sq_nonneg _) (Frequency.one_le k 0)
  apply le_trans _ (show |M| *((2*π)^2*Load.traceMass w) ≤ _ from
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left mass (sq_nonneg _))
      (abs_nonneg M)).trans_eq (by ring))
  erw [← Load.trace_parseval,cell_eq (cw.pow 2),← integral_const_mul]
  refine (abs_integral_le_integral_abs (f := fun q => J q * f q ^ 2)).trans ?_
  apply integral_mono_ae (cell_integrable (cj.mul (cf.continuous.pow 2)).abs)
    (cell_integrable (continuous_const.mul (cw.pow 2)))
  have cm : cellMeasure = (volume : Measure Plane).restrict angularCell := by
    rw [cellMeasure,Measure.restrict_congr_set Ioc_ae_eq_Icc,Measure.prod_restrict,
      Measure.volume_eq_prod ℝ ℝ]
    rfl
  rw [cm]
  filter_upwards [ae_restrict_mem cp.measurableSet] with q hq
  have h : |J q / a q ^ 2| ≤ |M| := (b q hq).trans (le_abs_self _)
  rw [abs_div,abs_of_nonneg (sq_nonneg (a q)),div_le_iff₀ (sq_pos_of_pos (p q))] at h
  change |J q * f q ^ 2| ≤ |M| * w q ^ 2
  rw [abs_mul,abs_of_nonneg (sq_nonneg (f q))]
  exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans_eq (by unfold w a; ring)

theorem Strong.energy {D : Set Space} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : ℕ → Space → E} (x : Strong D X 0) :
    Tendsto (fun n => ∫ y in D, ‖X n y‖^2) atTop (𝓝 0) := by
  obtain ⟨m,h⟩ := x
  have t := h.norm.pow 2
  rw [norm_zero,zero_pow (by norm_num : 2 ≠ 0)] at t
  apply t.congr'
  filter_upwards with n
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(m n).coeFn_toLp] with y hy
  rw [hy,real_inner_self_eq_norm_sq]

theorem potential_zero (i : CurvedFace) {J : Label} (cj : Continuous J)
    {f : ℕ → Label} (cf : ∀ n, ContDiff ℝ 1 (f n)) (pf : ∀ n, Periodic (f n))
    (d : Tendsto (fun n => i.loadHalf (f n)) atTop (𝓝 0)) :
    Tendsto (fun n => Load.potential J (f n)) atTop (𝓝 0) := by
  obtain ⟨C,_,b⟩ := potential_bound i cj
  have c := d.const_mul C
  rw [mul_zero] at c
  exact squeeze_zero_norm (fun n => b (f n) (cf n) (pf n)) c

end WallClose
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
