/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxIteration
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatGate
public import PlasmaLean.Design.CircularMovingGraphRelColumnHarmonic

/-! # An annular gate and a geometric multiplier for the inverse cube -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Relaxation

/-- The gate is one on [2a,R] and vanishes off the larger annulus.
Use one-dimensional bumps in the squared radius to guarantee radiality. -/
structure Window where
  a : ℝ
  R : ℝ
  pa : 0 < a
  less : 2*a < R

namespace Window
variable (w : Window)

theorem pr : 0 < w.R := lt_trans (by have := w.pa; positivity) w.less

def cut {a : ℝ} (p : 0 < a) : ContDiffBump (0 : ℝ) :=
  ⟨a^2,(2*a)^2,by positivity,by nlinarith⟩

def gate (v : Space) : ℝ :=
  cut w.pr (‖v‖^2) * (1 - cut w.pa (‖v‖^2))

variable {v : Space}

theorem gate_bounds (v : Space) : w.gate v ∈ Icc (0:ℝ) 1 := by
  have k : 0 ≤ 1 - cut w.pa (‖v‖^2) := sub_nonneg.mpr (cut w.pa).le_one
  exact ⟨mul_nonneg (cut w.pr).nonneg k,
    (mul_le_of_le_one_left k (cut w.pr).le_one).trans (sub_le_self _ (cut w.pa).nonneg)⟩

theorem cut_one {a : ℝ} (p : 0 < a) (h : ‖v‖ ≤ a) : cut p (‖v‖^2) = 1 := by
  apply (cut p).one_of_mem_closedBall
  rw [mem_closedBall_zero_iff,Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) h _

theorem cut_zero {a : ℝ} (p : 0 < a) (h : 2*a ≤ ‖v‖) : cut p (‖v‖^2) = 0 := by
  apply (cut p).zero_of_le_dist
  rw [dist_zero_right,Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (by positivity) h _

theorem small (h : ‖v‖ ≤ w.a) : w.gate v = 0 := by
  rw [gate,cut_one w.pa h,sub_self,mul_zero]

theorem large (h : 2*w.R ≤ ‖v‖) : w.gate v = 0 := by
  rw [gate,cut_zero w.pr h,zero_mul]

theorem full (h : 2*w.a ≤ ‖v‖) (k : ‖v‖ ≤ w.R) : w.gate v = 1 := by
  rw [gate,cut_one w.pr k,cut_zero w.pa h,sub_zero,mul_one]

theorem smooth : ContDiff ℝ ∞ w.gate := by
  have h : ContDiff ℝ ∞ (fun p : Space => ‖p‖^2) := contDiff_id.norm_sq (𝕜:=ℝ)
  exact ((cut w.pr).contDiff.comp h).mul
    (contDiff_const.sub ((cut w.pa).contDiff.comp h))

def q (p : Space) := 1 - w.a^3 / ‖p‖^3

def ρ := 1 - w.a^3/(2*w.R)^3

theorem ratio : w.ρ ∈ Ico (0:ℝ) 1 := by
  have := w.pa
  have := w.pr
  refine ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr ?_),
    sub_lt_self _ (by positivity)⟩
  exact pow_le_pow_left₀ w.pa.le (by linarith [w.less,w.pa]) _

theorem q_bounds (h : w.gate v ≠ 0) : w.q v ∈ Icc (0:ℝ) w.ρ := by
  have a : w.a < ‖v‖ := lt_of_not_ge fun l => h (w.small l)
  have b : ‖v‖ < 2*w.R := lt_of_not_ge fun l => h (w.large l)
  have p := w.pa.trans a
  exact ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr
    (pow_le_pow_left₀ w.pa.le a.le _)),sub_le_sub_left
    (div_le_div_of_nonneg_left (pow_nonneg w.pa.le _) (by positivity)
      (pow_le_pow_left₀ p.le b.le _)) _⟩

end Window

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
