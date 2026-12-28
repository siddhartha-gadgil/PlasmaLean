/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatFlight

/-! # Momentum localization away from a degenerate angular direction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Transit.Heat

open Pulse Rel.Average Rel.Kernel Column.Change

variable {t u v s h b R r z x y L a A K : ℝ}


open Bath

variable {m α : ℝ} {p : Space}

def gate (pa : 0 < a) (L : ℝ) (p : Space) :=
  Spatial.bump L p * (1 - core (show 0 < 2*a by positivity) p)

theorem gate_smooth (pa : 0 < a) (L : ℝ) : ContDiff ℝ ∞ (gate pa L) :=
  (Spatial.bump L).contDiff.mul (contDiff_const.sub (core_smooth _))

theorem gate_bounds (pa : 0 < a) (L : ℝ) (p : Space) :
    0 ≤ gate pa L p ∧ gate pa L p ≤ 1 := by
  unfold gate
  have q : 0 ≤ core (show 0 < 2*a by positivity) p := (cut _).nonneg
  have h : 0 ≤ 1 - core (show 0 < 2*a by positivity) p := sub_nonneg.mpr (cut _).le_one
  exact ⟨mul_nonneg (Spatial.bump L).nonneg h,
    (mul_le_of_le_one_left h (Spatial.bump L).le_one).trans (sub_le_self _ q)⟩

theorem gate_full (pa : 0 < a) (hp : ‖p‖ ≤ L) (h : 4*a ≤ |p 0|) :
    gate pa L p = 1 := by
  have r : p ∈ closedBall (0:Space) (Spatial.bump L).rIn := by
    rw [mem_closedBall_zero_iff]
    exact hp.trans ((le_abs_self _).trans (lt_add_one _).le)
  rw [gate,(Spatial.bump L).one_of_mem_closedBall r,core_zero _ (by linarith),sub_zero,mul_one]

theorem gate_small (pa : 0 < a) (L : ℝ) (h : |p 0| ≤ 2*a) :
    gate pa L p = 0 := by rw [gate,core_one _ h,sub_self,mul_zero]

theorem gate_near (pa : 0 < a) (L : ℝ) (h : |p 0| < 2*a) :
    gate pa L =ᶠ[𝓝 p] (fun _ => 0) := by
  have c : Continuous (fun x : Space => |x 0|) := by fun_prop
  exact ((c.tendsto p).eventually (gt_mem_nhds h)).mono (fun _ b => gate_small pa L (le_of_lt b))

theorem rate_lap (pa : 0 < a) (m α L s b y : ℝ) (p : Space) :
    α / ‖p‖^3 * AngleTest.lap
      (profile (gate pa L) (spread pa m α) (normal m) s b y) p =
    rate pa α p * AngleTest.lap
      (profile (gate pa L) (spread pa m α) (normal m) s b y) p := by
  by_cases h : 2*a ≤ |p 0|
  · rw [rate_eq pa h]
  rw [profile_lap_zero (gate_near pa L (not_le.mp h)),mul_zero,mul_zero]

theorem match_principal (pa : 0 < a) (m α L : ℝ) (p : Space) :
    gate pa L p * 3 * spread pa m α p =
      gate pa L p * rate pa α p * dispersion m p := by
  rcases le_total (2*a) |p 0| with h|h
  · rw [spread,core_zero pa h]
    ring
  rw [gate_small pa L h]
  simp

theorem lap_const (k : ℝ) (f : Space → ℝ) (p : Space) :
    AngleTest.lap (fun q => k*f q) p = k * AngleTest.lap f p := by
  have r (i : Fin 3) (g : Space → ℝ) : rot i (fun q => k*g q) = fun q => k*rot i g q :=
    funext fun x => deriv_const_mul_field (v:=AngleTest.curve g i x) k
  rw [lap_eq,lap_eq,Finset.mul_sum]
  simp_rw [r]

end Conduction.Transit.Heat
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
