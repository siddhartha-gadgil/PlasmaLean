/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularModeSeries

/-! # The angular cohomological equation on complex strips -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

structure StripFunction (s A : ℝ) (f : Angles → ℂ) : Prop where
  hol : ∀ z ∈ strip s, DifferentiableAt ℂ f z
  bound : ∀ z ∈ strip s, ‖f z‖ ≤ A
  pa : ∀ x y : ℂ, f (x+2*π,y) = f (x,y)
  pu : ∀ x y : ℂ, f (x,y+2*π) = f (x,y)

variable {a : Mode → ℂ} {ω γ A s σ : ℝ}

theorem inverse_series (hp : 0 < γ) (hg : γ ≤ 1) (hw : ω ∈ retained γ 3)
    (ha : 0 ≤ A) (h : Decay a A s 0) (hz : a 0 = 0) (hs : 0 < σ) (hu : σ ≤ 1) :
    let v := series (invert ω a)
    StripFunction (s-σ) (1728*(A/γ)/σ^5) v ∧
      ∀ z ∈ strip (s-σ), fderiv ℂ v z ((ω:ℂ),1) = series a z ∧
        ‖fderiv ℂ v z‖ ≤ 13824*(A/γ)/σ^6 := by
  have inv := invert_decay hp hg hw ha h
  have pos := div_nonneg ha hp.le
  refine ⟨⟨fun z h' => (inv.diff pos hs hu h').differentiableAt,?_,?_,?_⟩,?_⟩
  · intro z h'
    have bd := (inv.sum pos hs hu h').2
    norm_num [Nat.factorial] at bd
    exact bd
  · intro x y
    exact tsum_congr fun k => by rw [wave_a]
  · intro x y
    exact tsum_congr fun k => by rw [wave_u]
  · intro z h'
    constructor
    · rw [inv.apply pos hs hu h']
      apply tsum_congr
      intro k
      rw [mul_right_comm,invert_eq hp hg hw hz]
    · rw [(inv.diff pos hs hu h').fderiv]
      have bd := (dominated (f := fun k => modeD (invert ω a) k z)
        pos hs hu (inv.dterm pos hs h')).2
      norm_num [Nat.factorial] at bd
      exact bd

end PlasmaLean.Circular.CoilControl.Newton
