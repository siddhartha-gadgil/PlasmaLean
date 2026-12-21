/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularNewtonBudget
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! # Uniform convergence of the holomorphic period corrections -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

structure Disc (d : Budget) (ρ : ℝ) (b : ℕ → ℂ → ℂ) : Prop where
  initial : ∀ z ∈ Metric.ball (0 : ℂ) ρ, b 0 z = 0
  hol : ∀ n, DifferentiableOn ℂ (b n) (Metric.ball 0 ρ)
  step : ∀ n, ∀ z ∈ Metric.ball (0 : ℂ) ρ, dist (b n z) (b (n+1) z) ≤ d.cost n

theorem Disc.limit {d : Budget} {ρ : ℝ} {b : ℕ → ℂ → ℂ} (h : Disc d ρ b) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 ρ) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) ρ, ‖f z‖ ≤ 1/2) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) ρ, Tendsto (fun n => b n z) atTop (𝓝 (f z)) := by
  obtain ⟨f,uf,bd⟩ := uniform_steps d.summable h.step
  refine ⟨f,uf.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall h.hol)
    Metric.isOpen_ball,?_,fun _ hz => uf.tendsto_at hz⟩
  intro z hz
  simpa [h.initial z hz] using (bd z hz).trans d.total

end PlasmaLean.Circular.CoilControl.Newton
