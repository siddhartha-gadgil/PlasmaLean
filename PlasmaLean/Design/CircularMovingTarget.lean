/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingRealization

/-! # Prescribed return current from a central graph and analytic comparisons -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval NNReal

open Metric




open JetData





theorem window_neighbor {η γ δ a : ℝ} (hp : 0 < η) (ha : a ∈ retained η 3)
    (pg : 0 < γ) (bound : 8192*γ ≤ min η 1) (pd : 0 < δ) :
    a ∈ threeWindow γ δ a ∧ ∃ x ∈ threeWindow γ δ a, a < x := by
  have b := le_min_iff.mp bound
  have ini : a ∈ retained γ 3 := fun j hj n =>
    (div_le_div_of_nonneg_right (by linarith [b.1] : γ ≤ η) (by positivity)).trans (ha j hj n)
  have h := simultaneous_three (f := id) (g := id) (c := a) hp ha ha one_pos pg
    (by simpa using b.1) (by simpa using b.2) le_rfl rfl rfl
    LipschitzWith.id LipschitzWith.id AntilipschitzWith.id AntilipschitzWith.id
  obtain ⟨d,⟨⟨x,hx,mx,_⟩,_⟩,hd⟩ := (h.and
    ((eventually_lt_nhds pd).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨⟨ini,by simp [pd.le]⟩,x,⟨mx,by
    change |x-a| ≤ δ
    rw [abs_of_pos (sub_pos.mpr hx.1)]
    linarith [hx.2]⟩,hx.1⟩

theorem surface_match {η γ δ a b D C r R m M β : ℝ} (S : ℝ → GaugeSurface m M)
    (hp : 0 < η) (ha : a ∈ retained η 3) (hb : b ∈ retained η 3)
    (pg : 0 < γ) (bound : 8192 * threeRatio D C r R (1/2) 2 m M * γ ≤ min η 1)
    (pd : 0 < δ) (central : (S a).U.HasPeriod b (-β))
    (p : 0 < D) (small : C*D < r) (width : 2*δ+|a-b| ≤ D) (hm : 0 < m) (hM : 0 < M)
    (data : ∀ f ∈ threeWindow γ δ b, ∀ x ∈ threeWindow γ δ a, ∀ y ∈ threeWindow γ δ a,
      y < x → SurfacePair D C r R f x y (S y) (S x)) :
    let B := fun z : ℝ × ℝ => (S z.1).period z.2 - -β
    (∀ x ∈ threeWindow γ δ a, ∀ f ∈ threeWindow γ δ b, (S x).AnalyticPeriod f ((S x).period f)) ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      (∃ x ∈ Ioo a (a+h), ∃ y ∈ Ioo b (b+h), ThreeMatched γ δ a b B x y ∧ (S x).AnalyticPeriod y (-β)) ∧
      (∃ x ∈ Ioo (a-h) a, ∃ y ∈ Ioo (b-h) b, ThreeMatched γ δ a b B x y ∧ (S x).AnalyticPeriod y (-β)) := by
  intro B
  have ratio : 1 ≤ threeRatio D C r R (1/2) 2 m M := by
    let u := min (r-C*D) (1/(M*2^2))
    let v := max u (max (R+C*D) (1/(m*(1/2)^2)))
    change 1 ≤ 2*v/u
    have pu : 0 < u := lt_min (sub_pos.mpr small) (by positivity)
    have uv : u ≤ v := le_max_left _ _
    rw [le_div_iff₀ pu]
    linarith
  have bd : 8192*γ ≤ min η 1 := by nlinarith
  obtain ⟨ma,z,mz,az⟩ := window_neighbor hp ha pg bd pd
  have pair (f) (hf : f ∈ threeWindow γ δ b) (x) (hx : x ∈ threeWindow γ δ a)
      (y) (hy : y ∈ threeWindow γ δ a) (lt : y < x) :=
    (data f hf x hx y hy lt).realize hm hM (by
      have dx : |x-a| ≤ δ := hx.2
      have dy : |y-a| ≤ δ := hy.2
      linarith [(abs_le.mp dx).2,(abs_le.mp dy).1,abs_nonneg (a-b)]) (by
      have yf : |y-a| ≤ δ := hy.2
      have fb : |f-b| ≤ δ := hf.2
      rw [abs_le] at yf fb ⊢
      constructor <;> linarith [le_abs_self (a-b),neg_le_abs (a-b)])
  have an (x) (hx : x ∈ threeWindow γ δ a) (f) (hf : f ∈ threeWindow γ δ b) :
      (S x).AnalyticPeriod f ((S x).period f) := by
    rcases lt_or_ge a x with e|e
    · exact (pair f hf x hx a ma e).2.1
    exact (pair f hf z mz x hx (e.trans_lt az)).1
  refine ⟨an,?_⟩
  have sol := target_match (B := fun z => (S z.1).period z.2) hp ha hb pg bound pd
    ((S a).period_eq hm hM central) p small hm hM
    (fun f hf => pair_family (freq := f) fun x hx y hy lt =>
      ⟨by
        have dx : |x-a| ≤ δ := hx.2
        have dy : |y-a| ≤ δ := hy.2
        linarith [(abs_le.mp dx).2,(abs_le.mp dy).1,abs_nonneg (a-b)],
        (pair f hf x hx y hy lt).2.2⟩)
    (fun x hx => ⟨_,_,(S x).U,fun f hf => (S x).of_analytic (an x hx f hf)⟩)
  have real {x y} (e : ThreeMatched γ δ a b B x y) : (S x).AnalyticPeriod y (-β) := by
    have eq : (S x).period y = -β := sub_eq_zero.mp e.cancel
    rw [← eq]
    exact an x e.mem.1 y e.mem.2
  filter_upwards [sol] with h good
  obtain ⟨⟨x,hx,y,hy,e⟩,⟨u,hu,v,hv,d⟩⟩ := good
  exact ⟨⟨x,hx,y,hy,e,real e⟩,u,hu,v,hv,d,real d⟩

end PlasmaLean.Circular.CoilControl.Newton
