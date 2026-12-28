/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatTracePhysical

/-! # Gaussian mass and convergence against bounded continuous tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Transit.Heat.Signed

open Pulse Rel.Average Rel.Kernel Column.Change

variable {t u s h b R r z x y L a A K : ℝ}


def normalization := ∫ s, bell 1 s

theorem bell_int : Integrable (bell 1) := by
  have c : Continuous (bell 1) := by unfold bell; fun_prop
  refine envelope_int_one.mono' c.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_pos (bell_pos zero_lt_one _)]
  exact bell_envelope zero_lt_one x

theorem normalization_pos : 0 < normalization :=
  integral_pos_of_integrable_nonneg_ne_zero
    (by unfold bell; fun_prop) bell_int (fun x => (bell_pos zero_lt_one x).le)
    (bell_pos zero_lt_one 0).ne'

def averageTest (g : ℝ → ℝ) (b x : ℝ) :=
  ∫ s, bell 1 s * g (x-b*s)

variable {g : ℝ → ℝ}

theorem average_eq (g : ℝ → ℝ) (pb : 0 < b) (x : ℝ) :
    (∫ z, g z * bell (b^2) (x-z)) = averageTest g b x := by
  rw [←integral_sub_left_eq_self _ volume x]
  simp only [sub_sub_cancel]
  have e := Measure.integral_comp_smul_of_nonneg volume
    (fun z : ℝ => g (x-z) * bell (b^2) z) b (hR:=pb.le)
  simp only [Module.finrank_self,pow_one,smul_eq_mul] at e
  replace e := congrArg (b * ·) e
  rw [mul_inv_cancel_left₀ pb.ne'] at e
  rw [←e,←integral_const_mul,averageTest]
  apply integral_congr_ae
  filter_upwards with s
  have l := bell_scale pb zero_lt_one s 0
  simp only [mul_one,mul_zero,sub_zero,one_pow] at l
  rw [l]
  field_simp

theorem average_bound (h : ∀ x, ‖g x‖ ≤ K) (b x : ℝ) :
    ‖averageTest g b x‖ ≤ normalization * K := by
  rw [normalization,←integral_mul_const]
  apply norm_integral_le_of_norm_le (bell_int.mul_const K)
  filter_upwards with s
  rw [norm_mul,Real.norm_of_nonneg (bell_pos zero_lt_one _).le]
  exact mul_le_mul_of_nonneg_left (h _) (bell_pos zero_lt_one _).le

theorem average_limit (c : Continuous g) (h : ∀ x, ‖g x‖ ≤ K) (x : ℝ) :
    Tendsto (fun b => averageTest g b x) (𝓝[>] (0:ℝ)) (𝓝 (normalization * g x)) := by
  rw [normalization,←integral_mul_const]
  apply tendsto_integral_filter_of_dominated_convergence
    (F:=fun b s => bell 1 s * g (x-b*s)) (fun s => bell 1 s * K) _ _ (bell_int.mul_const K)
  · filter_upwards with s
    have y : Continuous (fun b => bell 1 s * g (x-b*s)) := by fun_prop
    simpa only [zero_mul,sub_zero] using
      (y.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  · filter_upwards with b
    exact (bell_int.aestronglyMeasurable.mul
      (show Continuous (fun s => g (x-b*s)) by fun_prop).aestronglyMeasurable)
  filter_upwards with b
  filter_upwards with s
  rw [norm_mul,Real.norm_of_nonneg (bell_pos zero_lt_one _).le]
  exact mul_le_mul_of_nonneg_left (h _) (bell_pos zero_lt_one _).le


end Conduction.Transit.Heat.Signed
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
