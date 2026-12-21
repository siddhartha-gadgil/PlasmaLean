/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPrepareMove

/-! # Selection from a balanced seed and analytic bounds at its winding -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open Metric JetData

/-- The input contains no iterates or smallness schedule. -/
structure Seed (d : Settings) where
  a : ℝ
  H : ℂ → Angles → Angles → ℂ
  V : ℂ → Angles → Angles → ℂ
  seed : Lift
  start : OnDisc seed d.ρ d.s
  J : ∀ t ∈ ball (0:ℂ) d.ρ, ∀ z ∈ strip d.s, ((seed t).state z).2.2.1 = 1
  balanced : ∀ z ∈ strip d.s, errorSize a (H 0 z) (V 0 z) ((seed 0).state z) = 0
  retained_seed : a ∈ retained (2*d.γ) 1
  period : ∀ t ∈ ball (0:ℂ) d.ρ, (seed t).b = 0
  label : ∀ t : ℝ, (t:ℂ) ∈ ball (0:ℂ) d.ρ → slice (seed t).X = Prod.fst

namespace Seed
variable {d : Settings} (u : Seed d)

def setup : Setup (d.plan (d.choose u.a).run) :=
  ⟨u.a,u.H,u.V,u.seed,u.start,u.J,u.balanced⟩

def wider : Setup (d.enlarge.plan (d.enlarge.choose u.a).run) :=
  ⟨u.a,u.H,u.V,u.seed,u.start,u.J,u.balanced⟩

theorem move (h : u.setup.Tube u.a) {ω : ℝ} (le : |ω-u.a| ≤ 1) : u.wider.Tube ω := by
  have field {F} (b : u.setup.AnalyticField F) : u.wider.AnalyticField F :=
    ⟨b.hol,b.xa,b.xu,b.real⟩
  refine ⟨field h.H,field h.V,field h.Q,h.ind,h.diff,h.bounds,h.lower,?_⟩
  intro t z v hv
  obtain ⟨e,r⟩ := h.localBound t z v hv
  refine ⟨⟨e.hol,fun y hy => (e.bound y hy).trans
    (le_add_of_nonneg_right (add_nonneg d.hL d.hr.le))⟩,?_⟩
  exact winding_move r (h.bounds t z v hv).1 le

theorem select {H V : ℝ → Ham} {m M : ℝ} (pm : 0 < m) (pM : 0 < M)
    (h : u.setup.Tube u.a)
    (compat : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ U : Domain (H t) (V t) m M, u.setup.Compatible t U) :
    ∃ T : Set ℝ, MeasurableSet T ∧ T ⊆ Ioi 0 ∧
      Tendsto (fun h => (volume (T ∩ Ioc 0 h)).toReal / h) (𝓝[>] 0) (𝓝 1) ∧
      ∀ t ∈ T, ∃ x ∈ patch u.a (2*d.γ) 1, Irrational x ∧
        ∃ U : Domain (H t) (V t) m M, ∃ g : TiltGraph (H t) (V t) (1/2) 2 x 0,
          ∀ z, (z,g.mom z) ∈ U.S := by
  refine Setup.tube_selection (u := u.wider) (R := 1) pm pM (d.enlarge.choose u.a).pos
    one_pos u.retained_seed u.period u.label ?_ compat
  intro x hx
  refine ⟨(d.enlarge.choose u.a).ok x hx,u.move h ?_⟩
  have mem : x ∈ Icc (u.a-1) (u.a+1) := hx.2
  exact abs_le.mpr (by constructor <;> linarith [mem.1,mem.2])

end Seed

end PlasmaLean.Circular.CoilControl.Newton
