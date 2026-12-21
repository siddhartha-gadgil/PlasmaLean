/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGermTrace

/-! # Density-one pressure jumps on a real analytic immersion -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

def PressureDrops (K B : Map3) (ω γ : ℝ) :=
  ∃ r : ℝ, 0 < r ∧ ∃ T : Set ℝ, MeasurableSet T ∧ T ⊆ Ioi 0 ∧
    Tendsto (fun h => (volume (T ∩ Ioc 0 h)).toReal / h) (𝓝[>] 0) (𝓝 1) ∧
    ∀ t ∈ T, ∃ x ∈ patch ω (2*γ) 1, Irrational x ∧ Nonempty (AnalyticTrace K B t x r)

theorem ImmersedSeed.selection {K B : Map3} {ω γ : ℝ} (h : ImmersedSeed K B ω)
    (pg : 0 < γ) (lg : γ ≤ 1) (ha : ω ∈ retained (2*γ) 1) : PressureDrops K B ω γ := by
  obtain ⟨s⟩ := h.surface
  obtain ⟨r,pr,T,mt,pt,lim,ok⟩ := s.selection pg lg ha
  refine ⟨r,pr,T,mt,pt,lim,?_⟩
  intro t ht
  obtain ⟨x,hx,irr,G,tr,af,aa⟩ := ok t ht
  exact ⟨x,hx,irr,h.realize tr af aa⟩

end PlasmaLean.Circular.CoilControl.Newton
