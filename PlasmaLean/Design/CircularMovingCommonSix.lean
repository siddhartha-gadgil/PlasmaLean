/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingStripMetric

/-! # Uniform constants for restarting the analytic rotation iteration -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric PhaseData Stress

open RotationSeries


def restartCost (M K E b : ℝ) :=
  (|radiusCost M K * E| + 1)*2/(RotationSeries.budget (min (b/6) 1))^5

theorem restartCost_pos (M K E : ℝ) {b : ℝ} (pb : 0 < b) : 0 < restartCost M K E b := by
  have h := (budget_bounds (lt_min (by positivity : 0 < b/6) one_pos) (min_le_right _ _)).1
  unfold restartCost
  positivity

theorem fixed_restart {P : Angles → Angles} {q : Angles → ℂ} {H I : ℝ → ℝ} {T : Plane → Plane}
    {Ω γ M K J R d C E b : ℝ}
    (hit : IntersectionData T H I) (agree : ∀ x, P (embedPoint x) = embedPoint (T x))
    (hm : 1 ≤ M) (pg : 0 < γ) (pr : 0 < R) (pd : 0 < d) (pb : 0 < b) (pe : 0 ≤ E)
    (uniform : ∀ (Y : ℂ → Angles) (ω v e : ℝ), 0 < v → C*|ω-Ω| ≤ d →
      Trial P Y q H I ω γ M v d e → StepData P Y q ω v M K γ e J R ∧ Reality P Y q) :
    let D := restartCost M K E b
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ p : Plane in 𝓝 (Ω,Ω),
      p.2/(2*π) ∈ CoilControl.retained γ 6 →
      ∀ {Y : ℂ → Angles} {α l s : ℝ}, 0 < l → d/4 ≤ s → s ≤ d → α ≤ δ →
        Trial P Y q H I p.2 γ M (l+b) (s-d/4) (E*|p.2-p.1|) → CloseGraph Y H I α →
        ∃ Z : ℂ → Angles, Trial P Z q H I p.2 γ M l s 0 ∧
          CloseGraph Z H I (α+D*|p.2-p.1|) ∧
          ∀ z : ℂ, |z.im| < l → P (Z z) = Z (z+p.2) ∧ ‖Z z-Y z‖ ≤ D*|p.2-p.1| := by
  intro D
  obtain ⟨δ,L,pδ,_,solve⟩ := solve_six_restart hit
  let σ := min (b/6) 1
  have ps : 0 < σ := by unfold σ; positivity
  have unit : σ ≤ 1 := min_le_right _ _
  have bd : 0 < RotationSeries.budget σ := (budget_bounds ps unit).1
  have pD : 0 < D := restartCost_pos _ _ _ pb
  have small (A B : ℝ) (p : 0 < B) : ∀ᶠ x : Plane in 𝓝 (Ω,Ω), A*|x.2-x.1| < B := by
    have f : Continuous (fun x : Plane => A*|x.2-x.1|) := by fun_prop
    exact f.continuousAt.eventually (gt_mem_nhds (by simp [p]))
  have oc : ∀ᶠ x : Plane in 𝓝 (Ω,Ω), C*|x.2-Ω| < d :=
    (show Continuous (fun x : Plane => C*|x.2-Ω|) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simp [pd]))
  refine ⟨δ/2,half_pos pδ,?_⟩
  filter_upwards [oc,small D (d/4) (by positivity),small D R pr,small D (δ/2) (half_pos pδ),
    small (sixCost M K L J*E) ((RotationSeries.budget σ)^8/2^34) (by positivity)]
    with p cp od or' oδ oe
  intro hf Y α l s pl _ sd ad x near
  by_cases eq : p.2 = p.1
  · have zero : |p.2-p.1| = 0 := by simp [eq]
    rw [zero,mul_zero] at x
    rw [zero,mul_zero,add_zero]
    refine ⟨Y,(x.restrict_width (by linarith)).weaken (by linarith),near,?_⟩
    intro z hz
    have h := x.small z (by linarith)
    rw [mul_zero,zero_div,norm_le_zero_iff,RotationSeries.residual,sub_eq_zero] at h
    exact ⟨h,by simp⟩
  have po := abs_pos.mpr (sub_ne_zero.mpr eq)
  have first := (x.restrict_width (show l+6*σ ≤ l+b by
    linarith [show σ ≤ b/6 from min_le_left _ _])).weaken (D := s-D*|p.2-p.1|) (by linarith)
  have mv : radiusCost M K * (E*|p.2-p.1|) ≤ D*|p.2-p.1| *(RotationSeries.budget σ)^5/2 := by
    rw [← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) po.le) ?_
    exact le_of_eq (by change (|radiusCost M K * E| + 1)*|p.2-p.1| =
      ((|radiusCost M K * E| + 1)*2/(RotationSeries.budget σ)^5)*|p.2-p.1| * (RotationSeries.budget σ)^5 / 2
                       field_simp)
  exact solve agree hf pg first near
    (fun Y v e pv tr => uniform Y p.2 v e pv cp.le (tr.weaken sd)) hm (by positivity)
    ps unit pl (by positivity) or'.le (by linarith) (by rw [← mul_assoc]; exact oe.le) mv

end Persist

end PlasmaLean.Circular.Construction.Flow
