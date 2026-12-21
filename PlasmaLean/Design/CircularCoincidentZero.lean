/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCoincidentDrift

/-! # Zero circulation on the same torus with quantitative winding control -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData
open CoilControl

theorem IrrationalTorus.controlled_zero {p : Poly} {R z : ℝ → ℝ → ℝ} {ι γ : ℝ}
    (i : IrrationalTorus p R z ι) (ak : AnalyticOnNhd ℝ (torusMap R z) univ)
    (h : 0 < γ ∧ γ ≤ 1 ∧ ι ∈ retained (2*γ) 1) :
    ∃ d K : ℝ, 0 < d ∧ 0 < K ∧ ∃ T : Set ℝ,
      Tendsto (fun h => (volume (T ∩ Ioc 0 h)).toReal / h) (𝓝[>] 0) (𝓝 1) ∧
      ∀ t ∈ T, ∃ y ∈ retained γ 3, Irrational y ∧ |y-ι| < K*t ∧
        CollarTrace (torusMap R z) (target p ∘ torusMap R z) t y d := by
  obtain ⟨s⟩ := i.immersed ak
  obtain ⟨d,pd,D,F,⟨P⟩,good⟩ := s.windings h.1 h.2.1 h.2.2
  have pg : 0 < 2*γ := by linarith [h.1]
  obtain ⟨K,pk,drift⟩ := P.zero_drift pg h.2.2
  let A := fun t y => |y-ι| < K*t ∧
    CollarTrace (torusMap R z) (target p ∘ torusMap R z) t y d
  have g : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ y ∈ patch ι (2*γ) D, (F y t).re = 0 → A t y := by
    filter_upwards [good,drift] with t all small
    intro y hy e
    have tr := all y hy
    rw [e] at tr
    obtain ⟨a⟩ := tr
    let b : AnalyticTrace (torusMap R z) (target p ∘ torusMap R z) t y d :=
      ⟨a.F,a.A,a.X,a.c,a.af,a.aa,a.ax,fun x u => by simpa using a.fx x u,
        a.fu,a.px,a.pu,a.jac,a.xa,a.xu,a.dual,a.jump,a.flow⟩
    exact ⟨small y hy e,b,a.collar ak i.2.2.2.2.1⟩
  obtain ⟨T,_,_,lim,ok⟩ := select_period pg (by linarith [h.2.1]) h.2.2 P g
  refine ⟨d,K,pd,pk,T,lim,?_⟩
  intro t ht
  obtain ⟨y,hy,irr,_,res⟩ := ok t ht
  have ret := hy.1
  rw [mul_div_cancel_left₀ γ two_ne_zero] at ret
  exact ⟨y,ret,irr,res⟩

end PlasmaLean.Circular.Construction.Flow
