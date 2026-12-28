/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatTraceInterior

/-! # Smooth approximations to the half-plane current -/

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

def half (s : ℝ) : ℝ := if 0 < s then 1 else 0

def radial (n : ℕ) (s : ℝ) := smoothTransition (n*s)

def width (n : ℕ) := 1 / ((n:ℝ)+1)
theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

theorem half_meas : Measurable half :=
  (Measurable.indicator measurable_const measurableSet_Ioi : Measurable ((Ioi (0:ℝ)).indicator (fun _ => (1:ℝ))))

theorem radial_smooth (n : ℕ) : ContDiff ℝ ∞ (radial n) :=
  smoothTransition.contDiff.comp (show ContDiff ℝ ∞ (fun s : ℝ => n*s) by fun_prop)

theorem radial_le (n : ℕ) (s : ℝ) : radial n s ≤ half s := by
  by_cases h : 0 < s
  · rw [half,ite_eq_left h]
    exact smoothTransition.le_one _
  rw [half,ite_eq_right h,radial,smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h))]

theorem radial_nonneg (n : ℕ) (s : ℝ) : 0 ≤ radial n s := smoothTransition.nonneg _

theorem half_le (s : ℝ) : half s ≤ 1 := by unfold half; split <;> norm_num

theorem radial_tendsto (s : ℝ) : Tendsto (fun n => radial n s) atTop (𝓝 (half s)) := by
  apply tendsto_const_nhds.congr'
  by_cases h : 0 < s
  · filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const h).eventually
      (eventually_ge_atTop 1)] with n hn
    rw [half,ite_eq_left h,radial,smoothTransition.one_of_one_le hn]
  filter_upwards with n
  rw [half,ite_eq_right h,radial,smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h))]

theorem gate_tendsto (D : ℝ) :
    ∀ᵐ x ∂PhaseMoment.cap D, Tendsto (fun n => gate (width_pos n) D x) atTop (𝓝 1) := by
  have u : Tendsto (fun n => 4*width n) atTop (𝓝 0) := by
    simpa only [mul_zero,width] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (4:ℝ)
  filter_upwards [ae_restrict_of_ae momentum_ne,ae_restrict_mem measurableSet_ball] with x hx v
  apply tendsto_const_nhds.congr'
  filter_upwards [u.eventually_lt_const (abs_pos.mpr hx)] with n hn
  exact (gate_full (width_pos n) (mem_closedBall_zero_iff.mp (ball_subset_closedBall v)) hn.le).symm

theorem normal_bound (i : Fin 6) (p : Space) : |normal (masses i) p| ≤ 1 :=
  (Real.norm_eq_abs _).ge.trans ((PiLp.norm_apply_le _ 1).trans (V_bound (masses_pos i) p))

def meridian (pr : 0 < R) (D : ℝ) (i : Fin 6) (n : ℕ) : Detector (width n) R where
  pa := width_pos n
  ψ := fun x => Flux.cap pr x * radial n (x 0)
  W := fun p => gate (width_pos n) D p * normal (masses i) p
  xs := (Flux.cap pr).contDiff.mul ((radial_smooth n).comp (show ContDiff ℝ ∞
    (fun x : Space => x 0) by fun_prop))
  ps := (gate_smooth (width_pos n) D).mul (normal_smooth (masses_pos i))
  lx := by
    intro x
    rw [abs_mul,abs_of_nonneg (radial_nonneg _ _)]
    exact (mul_le_of_le_one_left (radial_nonneg n _) (mask_bound pr x)).trans
      ((radial_le n _).trans (half_le _))
  lp := by
    intro p
    have k := gate_bounds (width_pos n) D p
    rw [abs_mul,abs_of_nonneg k.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) k.2).trans (normal_bound i p)
  support := by
    intro x hx
    have l : (Flux.cap pr).rOut ≤ dist x 0 := (lt_of_not_ge hx).le
    rw [(Flux.cap pr).zero_of_le_dist l,zero_mul]
  compact := by
    apply HasCompactSupport.intro (Spatial.bump D).hasCompactSupport
    intro x hx
    simp [gate,notMem_tsupport_iff_eventuallyEq.mp hx |>.eq_of_nhds]
  small := fun p hp => by rw [gate_small _ _ hp,zero_mul]


end Conduction.Transit.Heat.Signed
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
