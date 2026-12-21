/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularNewtonDisc
public import PlasmaLean.Design.CircularNewtonConvert
public import PlasmaLean.Design.CircularTiltSelection

/-! # Sequences of approximate graphs over a common pressure disc -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

/-- No limit graph, inverse coordinate, or limiting period is supplied.
The estimates must be uniform in the retained winding and pressure. -/
structure Scheme (a γ R : ℝ) (H V : ℝ → Ham) where
  budget : Budget
  ρ : ℝ
  radius : 0 < R
  pos : 0 < ρ
  b : ℝ → ℕ → ℂ → ℂ
  disc : ∀ x ∈ patch a γ R, Disc budget ρ (b x)
  seed : ∀ n, b a n 0 = 0
  m : ℝ
  M : ℝ
  pm : 0 < m
  pM : 0 < M
  stages : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ U : Domain (H t) (V t) m M,
    ∀ x ∈ patch a γ R, Nonempty (Orbit budget U x (fun n => (b x n t).re))

namespace Scheme
variable {a γ R : ℝ} {H V : ℝ → Ham} (p : Scheme a γ R H V)

theorem periods :
    ∃ F : ℝ → ℂ → ℂ, ∀ x ∈ patch a γ R,
      DifferentiableOn ℂ (F x) (Metric.ball 0 p.ρ) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) p.ρ, ‖F x z‖ ≤ 1/2) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) p.ρ, Tendsto (fun n => p.b x n z) atTop (𝓝 (F x z)) := by
  choose! F h using fun x hx => (p.disc x hx).limit
  exact ⟨F,h⟩

theorem realize :
    ∃ F : ℝ → ℂ → ℂ,
      (∀ x ∈ patch a γ R, DifferentiableOn ℂ (F x) (Metric.ball 0 p.ρ) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) p.ρ, ‖F x z‖ ≤ 1/2) ∧
      (a ∈ patch a γ R → F a 0 = 0) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ U : Domain (H t) (V t) p.m p.M,
        ∀ x ∈ patch a γ R, ∃ g : TiltGraph (H t) (V t) (1/2) 2 x (F x t).re,
          ∀ z, (z,g.mom z) ∈ U.S := by
  obtain ⟨F,h⟩ := p.periods
  refine ⟨F,fun x hx => ⟨(h x hx).1,(h x hx).2.1⟩,?_,?_⟩
  · intro ha
    have t := (h a ha).2.2 0 (Metric.mem_ball_self p.pos)
    simp only [p.seed] at t
    exact tendsto_nhds_unique t tendsto_const_nhds
  · filter_upwards [p.stages,(eventually_lt_nhds p.pos).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t stage small positive
    obtain ⟨U,app⟩ := stage
    refine ⟨U,?_⟩
    intro x hx
    obtain ⟨o⟩ := app x hx
    have mem : (t:ℂ) ∈ Metric.ball (0:ℂ) p.ρ := by
      simpa [Metric.mem_ball,abs_of_pos (show 0 < t from positive)] using small
    exact o.graph (Complex.continuous_re.continuousAt.tendsto.comp ((h x hx).2.2 _ mem))

end Scheme

end PlasmaLean.Circular.CoilControl.Newton
