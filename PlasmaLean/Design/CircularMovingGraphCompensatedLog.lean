/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCompensatedGenerator

/-! # Compensated momentum tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Compensated
open Fields MeasureTheory Set Filter Topology Real Metric Bath
open scoped RealInnerProductSpace

def envelope (ε r : ℝ) := w ε r + w ε r ^ 2 * r

variable {ε P : ℝ}

theorem radial (e : 0 < ε) (p : 0 ≤ P) :
    (∫ r in Ioo 0 P, r^2 * envelope ε r) ≤
      P + log (ε^2+P^2)/2 - log ε := by
  let f (r : ℝ) := r + log (ε^2+r^2)/2
  have d (r : ℝ) : HasDerivAt f (1+r*w ε r) r := by
    have h := (hasDerivAt_id' r).add
      (((((hasDerivAt_id' r).pow 2).const_add (ε^2)).log (by simp; positivity)).div_const 2)
    convert h using 1
    simp only [Pi.pow_apply,w]
    push_cast
    ring
  have l : Continuous (w ε) := by
    unfold w; exact Continuous.inv₀ (by fun_prop) (fun x => by positivity)
  have b : Continuous (fun r => 1+r*w ε r) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
    (b.intervalIntegrable 0 P)
  rw [intervalIntegral.integral_of_le p,← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h
  have v := b.continuousOn.integrableOn_Icc (μ := volume) (a := 0) (b := P)
  refine le_trans (integral_mono_of_nonneg ?_ (v.mono_set Ioo_subset_Icc_self) ?_)
    (h.le.trans_eq ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have := hr.1
    have := wp ε r
    unfold envelope
    positivity
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have n := wr ε hr.1
    have s := mul_le_mul_of_nonneg_right n (mul_nonneg hr.1.le (wp ε r))
    unfold envelope
    linarith
  simp only [f,zero_pow (by norm_num : 2 ≠ 0),add_zero,zero_add,Real.log_pow ε 2]
  push_cast
  ring

theorem polar (e : 0 < ε) (p : 0 ≤ P) :
    (∫ x in ball (0:Space) P, envelope ε ‖x‖) ≤
      3*volume.real (ball (0:Space) 1)*(P + log (ε^2+P^2)/2 - log ε) := by
  have a : (∫ x in ball (0:Space) P, envelope ε ‖x‖) =
      ∫ x : Space, (Iio P).indicator (envelope ε) ‖x‖ := by
    rw [← integral_indicator measurableSet_ball]
    simp [indicator]
  rw [a,integral_fun_norm_addHaar]
  simp only [Space,finrank_euclideanSpace_fin,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat]
  norm_num
  have e' (y : ℝ) : y^2 * (Iio P).indicator (envelope ε) y =
      (Iio P).indicator (fun z => z^2 * envelope ε z) y := by simp [indicator]
  simp_rw [e']
  rw [integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
    show Iio P ∩ Ioi (0:ℝ) = Ioo 0 P by rw [inter_comm];rfl]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (radial e p) (by positivity)

end PlasmaLean.Circular.Construction.Flow.Persist.Compensated
