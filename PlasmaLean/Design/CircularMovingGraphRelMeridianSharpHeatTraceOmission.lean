/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatTraceAperture

/-! # Vanishing loss from the radial switch and angular cutoff -/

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


open Bath Rel.Transfer Rel.Kernel.Local.Reaction Sample Transport MaxwellGroup PhaseMoment
variable {M N D J T ε : ℝ} {d : Calibrated} {par : Parameters}
    {f : ℝ → Space → Cell} {α : Fin 6 → ℝ} {i : Fin 6} {p X g : Space}
    {φ : Weight}

def omitted (n : ℕ) (D s : ℝ) (p : Space) :=
  half s - radial n s * gate (width_pos n) D p

theorem omitted_bounds (n : ℕ) (D s : ℝ) (p : Space) :
    0 ≤ omitted n D s p ∧ omitted n D s p ≤ 1 := by
  have l := gate_bounds (width_pos n) D p
  have j := radial_nonneg n s
  exact ⟨sub_nonneg.mpr ((mul_le_of_le_one_right j l.2).trans (radial_le n _)),
    (sub_le_self _ (mul_nonneg j l.1)).trans (half_le _)⟩

theorem omitted_int (n : ℕ) (D s : ℝ) :
    Integrable (omitted n D s) (PhaseMoment.cap D) := by
  have c : Continuous (omitted n D s) :=
    continuous_const.sub (continuous_const.mul (gate_smooth (width_pos n) D).continuous)
  exact (c.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    ball_subset_closedBall

def discarded (M D : ℝ) (n : ℕ) (s : ℝ) :=
  M * ∫ p, omitted n D s p ∂PhaseMoment.cap D

theorem discarded_nonneg (pM : 0 ≤ M) (D : ℝ) (n : ℕ) (s : ℝ) :
    0 ≤ discarded M D n s :=
  mul_nonneg pM (integral_nonneg fun _ => (omitted_bounds ..).1)

theorem discarded_bound (M D : ℝ) (n : ℕ) (s : ℝ) :
    ‖discarded M D n s‖ ≤ ‖M‖ * (1 * (PhaseMoment.cap D).real univ) := by
  rw [discarded,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply norm_integral_le_of_norm_le_const
  filter_upwards with p
  have b := omitted_bounds n D s p
  rw [Real.norm_eq_abs,abs_of_nonneg b.1]
  exact b.2

theorem discarded_meas (M D : ℝ) (n : ℕ) : Measurable (discarded M D n) := by
  have c : Measurable (fun y : ℝ × Space => omitted n D y.1 y.2) :=
    (half_meas.comp measurable_fst).sub
      (((radial_smooth n).continuous.measurable.comp measurable_fst).mul
        ((gate_smooth (width_pos n) D).continuous.measurable.comp measurable_snd))
  exact measurable_const.mul c.stronglyMeasurable.integral_prod_right.measurable

theorem discarded_tendsto (M D s : ℝ) : Tendsto (fun n => discarded M D n s) atTop (𝓝 0) := by
  have j (n : ℕ) : ∀ᵐ p ∂PhaseMoment.cap D, ‖omitted n D s p‖ ≤ 1 := by
    filter_upwards with p
    have b := omitted_bounds n D s p
    rw [Real.norm_eq_abs,abs_of_nonneg b.1]
    exact b.2
  have l : ∀ᵐ p ∂PhaseMoment.cap D, Tendsto (fun n => omitted n D s p) atTop (𝓝 0) := by
    filter_upwards [gate_tendsto D] with p h
    simpa only [omitted,mul_one,sub_self] using
      (((radial_tendsto s).mul h).const_sub (half s))
  have t := tendsto_integral_of_dominated_convergence (μ:=PhaseMoment.cap D)
    (F:=fun n => omitted n D s) (f:=fun _ => (0:ℝ)) (fun _ => 1)
    (fun n => (omitted_int n D s).aestronglyMeasurable) (integrable_const 1) j l
  simpa only [discarded,integral_zero,mul_zero] using t.const_mul M

def stripLoss (R M D : ℝ) (n : ℕ) :=
  ∫ q in closedBall (0:Cone.Tangent) (R+1), discarded M D n (q 0)

theorem stripLoss_small (R M D : ℝ) : Tendsto (stripLoss R M D) atTop (𝓝 0) := by
  let B := closedBall (0:Cone.Tangent) (R+1)
  have i : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall ..).measure_lt_top⟩
  have t := tendsto_integral_of_dominated_convergence (μ:=volume.restrict B)
    (F:=fun n q => discarded M D n (q 0)) (f:=fun _ => (0:ℝ))
    (fun _ => ‖M‖ * (1 * (PhaseMoment.cap D).real univ))
    (fun n => ((discarded_meas M D n).comp (show Measurable
      (fun q : Cone.Tangent => q 0) by fun_prop)).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun q => discarded_bound M D n (q 0))
    (ae_of_all _ fun q => discarded_tendsto M D (q 0))
  rw [integral_zero] at t
  exact t


end Conduction.Transit.Heat.Signed
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
