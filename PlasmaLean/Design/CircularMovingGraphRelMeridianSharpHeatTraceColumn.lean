/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatTraceOmission

/-! # Kinetic current in the positive radial half-space -/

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

def moment (i : Fin 6) (u : Cell) := ∫ p, u (i,p) * normal (masses i) p

def column (f : ℝ → Space → Cell) (i : Fin 6) (t : ℝ) (x : Space) :=
  half (x 0) * moment i (f t x)

def reading (f : ℝ → Space → Cell) (i : Fin 6) (b : ℝ) (y : ℝ × ℝ) :=
  sample (column f i y.1) b y.2

theorem moment_zero (i : Fin 6) : moment i 0 = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [species_ae (Lp.coeFn_zero ℝ 1 Species.μ) i] with p h
  simp only [h,Pi.zero_apply,zero_mul]

variable (v : FlowData f α)

theorem moment_eq (i : Fin 6) (t : ℝ) (x : Space) (F : Space → ℝ) :
    (∫ p, f t x (i,p) * F p) =
      ∫ p, v.profiles.f i t x p * F p ∂PhaseMoment.cap v.D := by
  rw [PhaseMoment.cap,←integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards [v.profiles.phase i t x] with p hp
  rw [hp]
  by_cases h : p ∈ ball (0:Space) v.D <;> simp [h]

theorem column_eq (i : Fin 6) (t : ℝ) (x : Space) :
    column f i t x = half (x 0) *
      (∫ p, v.profiles.f i t x p * normal (masses i) p ∂PhaseMoment.cap v.D) := by
  rw [column,moment,moment_eq v]

include v in
theorem column_off (i : Fin 6) (t : ℝ) {x : Space} (hx : x ∉ closedBall (0:Space) v.P) :
    column f i t x = 0 := by
  rw [column,v.traces.spatial t x hx,moment_zero,mul_zero]

include v in
theorem column_meas (i : Fin 6) (t : ℝ) : Measurable (column f i t) := by
  have m : Measurable (fun z : Space × Space => v.profiles.f i t z.1 z.2) :=
    (v.profiles.meas_f i).comp
      (show Measurable (fun z : Space × Space => ((t,z.1),z.2)) by fun_prop)
  have j := m.mul ((normal_smooth (masses_pos i)).continuous.measurable.comp measurable_snd)
  change Measurable (fun x => column f i t x)
  simp_rw [column_eq v]
  exact (half_meas.comp (show Measurable (fun x : Space => x 0) by fun_prop)).mul
    j.stronglyMeasurable.integral_prod_right.measurable

theorem column_bound (i : Fin 6) (t : ℝ) (x : Space) :
    ‖column f i t x‖ ≤ v.M * (PhaseMoment.cap v.D).real univ := by
  rw [column_eq v,norm_mul,Real.norm_eq_abs,abs_of_nonneg
    ((radial_nonneg 0 _).trans (radial_le ..))]
  apply le_trans (mul_le_of_le_one_left (norm_nonneg _) (half_le _))
  apply norm_integral_le_of_norm_le_const
  filter_upwards [f_bound v.profiles i t x] with p hp
  rw [norm_mul,Real.norm_eq_abs (normal _ _)]
  exact (mul_le_of_le_one_right (norm_nonneg _) (normal_bound i p)).trans hp

include v in
theorem column_int (i : Fin 6) (t : ℝ) : Integrable (column f i t) := by
  have : IsFiniteMeasure (volume.restrict (closedBall (0:Space) v.P)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s:=closedBall 0 v.P) ?_
    (fun _ => column_off v i t)
  exact Integrable.of_bound (column_meas v i t).aestronglyMeasurable _
    (ae_of_all _ fun x => column_bound v i t x)


end Conduction.Transit.Heat.Signed
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
