/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGreyScenarios

/-! # Secants of integrals along translated characteristic segments -/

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
open scoped ContDiff ENNReal


namespace Grey


/-- Signed lengths are allowed, so one formula works on both
sides of a spatial point. -/
def average (f : ℝ → ℝ) (s h : ℝ) := ∫ r in (0:ℝ)..1, f (s-h+h*r)

theorem average_zero (f : ℝ → ℝ) (s : ℝ) : average f s 0 = f s := by
  simp [average]

theorem average_span (f : ℝ → ℝ) (s h : ℝ) :
    (∫ r in (s-h)..s, f r) = h * average f s h := by
  by_cases e : h = 0
  · simp [e]
  unfold average
  rw [intervalIntegral.integral_comp_add_mul f e,smul_eq_mul,mul_zero,mul_one,
    add_zero,sub_add_cancel,mul_inv_cancel_left₀ e]

variable {X : Type} [TopologicalSpace X]

theorem continuous_average {f : X → ℝ → ℝ} {u l : X → ℝ}
    (c : Continuous (Function.uncurry f)) (p : Continuous u) (q : Continuous l) :
    Continuous (fun x => average (f x) (u x) (l x)) := by
  have h : Continuous (fun y : X × ℝ => (y.1,u y.1-l y.1+l y.1*y.2)) := by fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (a₀:=0) (μ:=volume) (f:=fun x r => f x (u x-l x+l x*r)) (c.comp h) continuous_const

theorem translated (f : ℝ → ℝ) (cf : Continuous f) (u t h : ℝ) :
    (∫ s in u..t, f (s-h)) - (∫ s in u..t, f s) = h*(average f u h-average f t h) := by
  rw [intervalIntegral.integral_comp_sub_right,mul_sub,← average_span,← average_span]
  linarith only [intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (cf.intervalIntegrable (u-h) u) (cf.intervalIntegrable u t),
    intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (cf.intervalIntegrable (u-h) (t-h))
      (cf.intervalIntegrable (t-h) t)]

theorem secant {f g : ℝ → ℝ} (c : Continuous g) (eq : ∀ h, f h - f 0 = h*g h) :
    HasDerivAt f (g 0) 0 := by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply (c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with h (ne : h ≠ 0)
  rw [smul_eq_mul,zero_add,eq,inv_mul_cancel_left₀ ne]

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
