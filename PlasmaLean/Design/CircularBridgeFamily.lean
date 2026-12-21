/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBridgeSlope
public import PlasmaLean.Design.CircularBridgeCauchy
public import PlasmaLean.Design.CircularBridgeSeed
public import PlasmaLean.Design.CircularDropSelection

/-! # Holomorphic pressure periods on the retained windings -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

def realJet (F : ℝ → ℂ → ℂ) (j : ℕ) (x t : ℝ) :=
  (iteratedDeriv j (F x) (t : ℂ)).re

structure PeriodFamily (a γ R : ℝ) (F : ℝ → ℂ → ℂ) where
  radius : 0 < R
  ρ : ℝ
  M : ℝ
  l : ℝ
  L : ℝ
  pos : 0 < ρ
  lower : 0 < l
  upper : 0 < L
  zero : (F a 0).re = 0
  hol : ∀ x ∈ patch a γ R, DifferentiableOn ℂ (F x) (Metric.ball 0 ρ)
  bound : ∀ x ∈ patch a γ R, ∀ z ∈ Metric.ball (0 : ℂ) ρ, ‖F x z‖ ≤ M
  slope : ∀ᶠ t : ℝ in 𝓝[>] 0, Bridge.Ordered (patch a γ R) l L (fun x => realJet F 0 x t)

namespace PeriodFamily
variable {a γ R : ℝ} {F : ℝ → ℂ → ℂ} (p : PeriodFamily a γ R F)

include p in
theorem analytic {x : ℝ} (hx : x ∈ patch a γ R) :
    AnalyticAt ℝ (realJet F 0 x) 0 := by
  have h : AnalyticAt ℂ (F x) (Complex.ofRealCLM 0) :=
    (p.hol x hx).analyticAt (by simpa using Metric.ball_mem_nhds (0:ℂ) p.pos)
  have g := (h.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt 0)
  simpa [realJet,Function.comp_def] using! (Complex.reCLM.analyticAt _).comp g

theorem inner {t : ℝ} (ht : t ∈ Ioc 0 (p.ρ/4)) :
    (t:ℂ) ∈ Metric.ball (0 : ℂ) (p.ρ/2) := by
  simp only [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht.1]
  linarith [ht.2,p.pos]

theorem diff (j : ℕ) {x t : ℝ} (hx : x ∈ patch a γ R) (ht : t ∈ Ioc 0 (p.ρ/4)) :
    HasDerivAt (realJet F j x) (realJet F (j+1) x t) t := by
  have an (i : ℕ) : AnalyticAt ℂ (iteratedDeriv i (F x)) (t:ℂ) := by
    induction i with
    | zero =>
      rw [iteratedDeriv_zero]
      exact (p.hol x hx).analyticAt (Metric.isOpen_ball.mem_nhds
        (Metric.ball_subset_ball (half_lt_self p.pos).le (p.inner ht)))
    | succ i ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv
  unfold realJet
  rw [iteratedDeriv_succ]
  exact (an j).differentiableAt.hasDerivAt.real_of_complex

end PeriodFamily

end PlasmaLean.Circular.CoilControl
