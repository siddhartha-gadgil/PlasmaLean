/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingStrong

/-! # Exact cancellation and angular mismatch for the same selected frequencies -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval NNReal

open Metric

open JetData

theorem separated_match {t η γ δ a b D C r R m M β : ℝ} (S : ℝ → MetricSheet t m M β)
    (hp : 0 < η) (ha : a ∈ retained η 3) (hb : b ∈ retained η 3)
    (pg : 0 < γ) (bound : 8192 * threeRatio D C r R (1/2) 2 m M * γ ≤ min η 1)
    (pd : 0 < δ) (central : (S a).U.HasPeriod b 0)
    (p : 0 < D) (small : C*D < r) (width : 2*δ+|a-b| ≤ D) (hm : 0 < m) (hM : 0 < M)
    (data : ∀ f ∈ threeWindow γ δ b, ∀ x ∈ threeWindow γ δ a, ∀ y ∈ threeWindow γ δ a,
      y < x → (S y).StrongPair (S x) D C r R f x y) :
    let B := fun z : ℝ × ℝ => (S z.1).relative.period z.2 - -β
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      (∃ x ∈ Ioo a (a+h), ∃ y ∈ Ioo b (b+h), ThreeMatched γ δ a b B x y ∧ Setup.Separated (S x).relative y x β) ∧
      (∃ x ∈ Ioo (a-h) a, ∃ y ∈ Ioo (b-h) b, ThreeMatched γ δ a b B x y ∧ Setup.Separated (S x).relative y x β) := by
  intro B
  have sol := metric_match S hp ha hb pg bound pd central p small width hm hM
    (fun f hf x hx y hy lt => (data f hf x hx y hy lt).prepared)
  have ratio : 1 ≤ threeRatio D C r R (1/2) 2 m M := by
    let u := min (r-C*D) (1/(M*2^2))
    let v := max u (max (R+C*D) (1/(m*(1/2)^2)))
    change 1 ≤ 2*v/u
    have pu : 0 < u := lt_min (sub_pos.mpr small) (by positivity)
    have uv : u ≤ v := le_max_left _ _
    rw [le_div_iff₀ pu]
    linarith
  obtain ⟨_,z,mz,az⟩ := window_neighbor hp ha pg (by nlinarith : 8192*γ ≤ min η 1) pd
  have get {x y : ℝ} (lt : x < z) (e : ThreeMatched γ δ a b B x y) :
      Setup.Separated (S x).relative y x β := by
    have dx : |x-a| ≤ δ := e.mem.1.2
    have dy : |y-b| ≤ δ := e.mem.2.2
    have close : |x-y| ≤ D := by
      rw [abs_le] at dx dy ⊢
      constructor <;> linarith [le_abs_self (a-b),neg_le_abs (a-b)]
    exact (data y e.mem.2 z mz x e.mem.1 lt).direction hm hM close (sub_eq_zero.mp e.cancel)
  filter_upwards [sol,(eventually_lt_nhds (sub_pos.mpr az)).filter_mono nhdsWithin_le_nhds]
    with h good hh
  obtain ⟨⟨x,hx,y,hy,e,_⟩,⟨u,hu,v,hv,d,_⟩⟩ := good
  exact ⟨⟨x,hx,y,hy,e,get (by linarith [hx.2]) e⟩,u,hu,v,hv,d,get (hu.2.trans az) d⟩

end PlasmaLean.Circular.CoilControl.Newton
