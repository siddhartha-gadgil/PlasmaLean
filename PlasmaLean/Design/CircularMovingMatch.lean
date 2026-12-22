/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingPair
public import PlasmaLean.Design.CircularGapThreePencil

/-! # Matching retained windings from pressure solver inputs -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval NNReal

open Metric





theorem moving_match {η γ δ a b D C r R m M : ℝ} {P : ℝ × ℝ → ℝ}
    (hp : 0 < η) (ha : a ∈ retained η 3) (hb : b ∈ retained η 3)
    (pg : 0 < γ) (bound : 8192 * threeRatio D C r R (1/2) 2 m M * γ ≤ min η 1)
    (pd : 0 < δ) (zero : P (a,b) = 0)
    (p : 0 < D) (small : C*D < r) (width : 2*δ ≤ D) (hm : 0 < m) (hM : 0 < M)
    (row : ∀ f ∈ threeWindow γ δ b, ∀ x ∈ threeWindow γ δ a, ∀ y ∈ threeWindow γ δ a,
      y < x → PairInput D C r R f x y (P (y,f)) (P (x,f)))
    (col : ∀ x ∈ threeWindow γ δ a, ∃ (H V : Ham) (U : Domain H V m M),
      ∀ y ∈ threeWindow γ δ b, U.HasPeriod y (P (x,y))) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      (∃ x ∈ Ioo a (a+h), ∃ y ∈ Ioo b (b+h), ThreeMatched γ δ a b P x y) ∧
      (∃ x ∈ Ioo (a-h) a, ∃ y ∈ Ioo (b-h) b, ThreeMatched γ δ a b P x y) := by
  apply three_pencil hp ha hb pg bound pd zero p small (by norm_num) (by norm_num) hm hM
  · intro f hf
    apply pair_family (freq := f)
    intro x hx y hy lt
    have dx : |x-a| ≤ δ := hx.2
    have dy : |y-a| ≤ δ := hy.2
    exact ⟨by linarith [(abs_le.mp dx).2,(abs_le.mp dy).1],row f hf x hx y hy lt⟩
  intro x hx
  obtain ⟨H,V,U,all⟩ := col x hx
  unfold Domain.HasPeriod at all
  choose G ran using all
  exact ⟨H,V,G,fun y hy z hz _ => U.comparison (X := G y hy) (Y := G z hz) (ran y hy) (ran z hz)⟩

end PlasmaLean.Circular.CoilControl.Newton
