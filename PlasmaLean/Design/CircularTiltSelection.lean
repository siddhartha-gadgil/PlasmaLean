/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTiltDistinct
public import PlasmaLean.Design.CircularBridgeSelection

/-! # Pressure selection from Hamilton–Jacobi graphs -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

/-- The graph hypotheses are imposed only for real drops and retained
windings. No order or disjointness is assumed. -/
structure GraphFamily (a γ R : ℝ) (F : ℝ → ℂ → ℂ) where
  radius : 0 < R
  ρ : ℝ
  B : ℝ
  pos : 0 < ρ
  zero : (F a 0).re = 0
  hol : ∀ x ∈ patch a γ R, DifferentiableOn ℂ (F x) (Metric.ball 0 ρ)
  bound : ∀ x ∈ patch a γ R, ∀ z ∈ Metric.ball (0 : ℂ) ρ, ‖F x z‖ ≤ B
  l : ℝ
  L : ℝ
  m : ℝ
  M : ℝ
  pl : 0 < l
  pL : 0 < L
  pm : 0 < m
  pM : 0 < M
  graphs : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ H V : ℝ × ℝ → ℝ → ℝ,
    ∃ G : ∀ x ∈ patch a γ R, TiltGraph H V l L x (F x t).re,
    ∀ x (hx : x ∈ patch a γ R) y (hy : y ∈ patch a γ R), x < y →
      TiltGraph.Curvature (G x hx) (G y hy) m M

variable {a γ R : ℝ} {F : ℝ → ℂ → ℂ}

def GraphFamily.period (p : GraphFamily a γ R F) : PeriodFamily a γ R F where
  radius := p.radius
  ρ := p.ρ
  M := p.B
  l := 1/(p.M*p.L^2)
  L := 1/(p.m*p.l^2)
  pos := p.pos
  lower := div_pos one_pos (mul_pos p.pM (pow_pos p.pL _))
  upper := div_pos one_pos (mul_pos p.pm (pow_pos p.pl _))
  zero := p.zero
  hol := p.hol
  bound := p.bound
  slope := by
    filter_upwards [p.graphs] with t graphs
    obtain ⟨H,V,G,curv⟩ := graphs
    intro x hx y hy le
    rcases le.eq_or_lt with rfl|lt
    · simp
    simpa [realJet] using (G x hx).slope (G y hy) p.pl p.pL p.pm p.pM (curv x hx y hy lt) lt


theorem select_graph {P : ℝ → ℝ → Prop}
    (hp : 0 < γ) (hg : γ ≤ 2) (ha : a ∈ retained γ 1)
    (p : GraphFamily a γ R F)
    (good : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ patch a γ R, (F x t).re = 0 → P t x) :
    ∃ T : Set ℝ, MeasurableSet T ∧ T ⊆ Ioi 0 ∧
      Tendsto (fun h => (volume (T ∩ Ioc 0 h)).toReal / h) (𝓝[>] 0) (𝓝 1) ∧
      ∀ t ∈ T, ∃ x ∈ patch a γ R, Irrational x ∧ (F x t).re = 0 ∧ P t x :=
  select_period hp hg ha p.period good

end PlasmaLean.Circular.CoilControl
