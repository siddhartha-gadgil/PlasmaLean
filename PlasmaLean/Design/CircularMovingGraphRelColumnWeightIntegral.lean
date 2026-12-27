/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWeight

/-! # Mass and logarithmic cost of the two-point momentum weights -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Metric Real

/-- Area of the angular factor in the radial decomposition. -/
def surface : ℝ := 3 * volume.real (ball (0:Space) 1)

theorem surface_nonneg : 0 ≤ surface := by unfold surface; positivity

private theorem polar (P : ℝ) (f : ℝ → ℝ) :
    (∫ x in ball (0:Space) P, f ‖x‖) = surface * ∫ r in Ioo 0 P, r^2 * f r := by
  have a : (∫ x in ball (0:Space) P, f ‖x‖) =
      ∫ x : Space, (Iio P).indicator f ‖x‖ := by
    rw [← integral_indicator measurableSet_ball]
    simp [indicator]
  rw [a,integral_fun_norm_addHaar]
  simp only [Space,finrank_euclideanSpace_fin,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat]
  norm_num
  have e (y : ℝ) : y^2 * (Iio P).indicator f y =
      (Iio P).indicator (fun z => z^2 * f z) y := by simp [indicator]
  simp_rw [e]
  rw [integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
    show Iio P ∩ Ioi (0:ℝ) = Ioo 0 P by rw [inter_comm];rfl,← mul_assoc]
  rfl

variable {ε P : ℝ}

theorem weight_continuous (e : 0 < ε) : Continuous (w ε) := by
  unfold w Compensated.w
  exact Continuous.inv₀ (by fun_prop) (fun _ => by positivity)

theorem weight_integrable (e : 0 < ε) (P : ℝ) :
    IntegrableOn (fun x : Space => w ε ‖x‖) (ball 0 P) := by
  exact (((weight_continuous e).comp continuous_norm).continuousOn.integrableOn_compact
    (isCompact_closedBall (0:Space) P)).mono_set ball_subset_closedBall

theorem cost_integrable (e : 0 < ε) (P : ℝ) :
    IntegrableOn (fun x : Space => w ε ‖x‖ / ‖x‖) (ball 0 P) := by
  rw [integrableOn_fun_norm_addHaar volume (f := fun r => w ε r / r)]
  simp only [Space,finrank_euclideanSpace_fin,smul_eq_mul]
  norm_num
  have h : Continuous (fun r => r * w ε r) := continuous_id.mul (weight_continuous e)
  refine IntegrableOn.congr_fun
    (h.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self) ?_ measurableSet_Ioo
  intro r hr
  have := hr.1
  field_simp

/-- Uniform in the regularization scale, including arbitrarily small balls. -/
theorem weight_mass (_e : 0 < ε) (p : 0 ≤ P) :
    (∫ x in ball (0:Space) P, w ε ‖x‖) ≤ surface * P := by
  rw [polar]
  apply mul_le_mul_of_nonneg_left _ surface_nonneg
  have a : (∫ _ in Ioo (0:ℝ) P, (1:ℝ)) = P := by
    simp [Real.volume_real_Ioo, p]
  refine le_trans (integral_mono_of_nonneg ?_ (integrableOn_const
    (measure_Ioo_lt_top (a := (0:ℝ)) (b := P)).ne) ?_) a.le
  · filter_upwards with r
    exact mul_nonneg (sq_nonneg r) (Compensated.wp ε r)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [mul_comm]
  exact Compensated.wr ε hr.1

/-- Exact radial integral for the energy multiplier. -/
theorem cost_exact (e : 0 < ε) (p : 0 ≤ P) :
    (∫ x in ball (0:Space) P, w ε ‖x‖ / ‖x‖) =
      surface * (log (ε^2+P^2)/2 + log (1/ε)) := by
  rw [polar P (fun r => w ε r/r)]
  congr 1
  let f (r : ℝ) := log (ε^2+r^2)/2
  have d (r : ℝ) : HasDerivAt f (r*w ε r) r := by
    have h := (((((hasDerivAt_id' r).pow 2).const_add (ε^2)).log
      (by simp; positivity)).div_const 2)
    convert h using 1
    simp only [Pi.pow_apply,w,Compensated.w]
    push_cast
    ring
  have b : Continuous (fun r => r*w ε r) := continuous_id.mul (weight_continuous e)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
    (b.intervalIntegrable 0 P)
  rw [intervalIntegral.integral_of_le p,← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h
  refine Eq.trans (setIntegral_congr_fun measurableSet_Ioo
    (f := fun r => r^2 * (w ε r / r)) (g := fun r => r*w ε r) ?_) (h.trans ?_)
  · intro r hr
    have := hr.1
    field_simp
  simp only [f,zero_pow (by norm_num : 2 ≠ 0),add_zero,Real.log_pow ε 2,
    one_div,Real.log_inv]
  push_cast
  ring

/-- A single logarithm suffices uniformly on the unit range of scales. -/
theorem cost_mass (e : 0 < ε) (h : ε ≤ 1) (p : 0 ≤ P) :
    (∫ x in ball (0:Space) P, w ε ‖x‖ / ‖x‖) ≤
      surface * (1 + log (1 + P^2)/2) * (1 + log (1/ε)) := by
  rw [cost_exact e p, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ surface_nonneg
  have a := Real.log_le_log (show 0 < ε^2+P^2 by positivity)
    (show ε^2+P^2 ≤ 1 + P^2 by nlinarith)
  have b := Real.log_nonneg (show 1 ≤ 1 + P^2 by linarith [sq_nonneg P])
  have c := Real.log_nonneg ((one_le_div e).mpr h)
  nlinarith

/-- In the unweighted run the entropy floor contributes no logarithm. -/
theorem floor_integrable (P : ℝ) :
    IntegrableOn (fun x : Space => 1 / ‖x‖) (ball 0 P) := by
  rw [integrableOn_fun_norm_addHaar volume (f := fun r => 1 / r)]
  simp only [Space,finrank_euclideanSpace_fin,smul_eq_mul]
  norm_num
  refine IntegrableOn.congr_fun
    ((continuous_id' (X := ℝ)).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self) ?_ measurableSet_Ioo
  intro r hr
  have := hr.1
  field_simp

theorem floor_mass (p : 0 ≤ P) :
    (∫ x in ball (0:Space) P, 1 / ‖x‖) = surface * (P^2/2) := by
  rw [polar P (fun r => 1/r)]
  congr 1
  have h : (∫ r in Ioo 0 P, r) = P^2/2 := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le p, integral_id]
    ring
  refine Eq.trans (setIntegral_congr_fun measurableSet_Ioo ?_) h
  intro r hr
  have := hr.1
  field_simp

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
