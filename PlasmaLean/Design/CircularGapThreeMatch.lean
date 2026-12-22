/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapDiagonalGraph
public import PlasmaLean.Design.CircularGapTwoThree

/-! # Matching retained exponent-three frequencies by separate slopes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval NNReal

def threeWindow (γ δ a : ℝ) := retained γ 3 ∩ {x : ℝ | |x-a| ≤ δ}

structure ThreeMatched (γ δ a b : ℝ) (B : ℝ × ℝ → ℝ) (x y : ℝ) : Prop where
  mem : x ∈ threeWindow γ δ a ∧ y ∈ threeWindow γ δ b
  irrational₁ : Irrational x
  irrational₂ : Irrational y
  cancel : B (x,y) = 0
  unique : ∀ z ∈ threeWindow γ δ b, B (x,z) = 0 → z = y
  barriers : ∃ θ : ℝ, 0 < θ ∧ θ < γ ∧ ∀ h : ℝ, 0 < h →
    (∃ z ∈ Ioo y (y+h), z ∈ retained θ 3) ∧ (∃ z ∈ Ioo (y-h) y, z ∈ retained θ 3)

theorem three_match {η γ δ a b A : ℝ} {B : ℝ × ℝ → ℝ} {k : ℝ≥0}
    (hp : 0 < η) (ha : a ∈ retained η 3) (hb : b ∈ retained η 3)
    (pg : 0 < γ) (small : 8192 * (2/(1-(k:ℝ))) * γ ≤ min η 1)
    (pd : 0 < δ) (pa : 0 < A) (hk : k < 1) (zero : B (a,b) = 0)
    (row : ∀ y ∈ threeWindow γ δ b, SlopeBand k (fun x => -(A*B (x,y))) (threeWindow γ δ a))
    (col : ∀ x ∈ threeWindow γ δ a, SlopeBand k (fun y => A*B (x,y)) (threeWindow γ δ b)) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      (∃ x ∈ Ioo a (a+h), ∃ y ∈ Ioo b (b+h), ThreeMatched γ δ a b B x y) ∧
      (∃ x ∈ Ioo (a-h) a, ∃ y ∈ Ioo (b-h) b, ThreeMatched γ δ a b B x y) := by
  obtain ⟨r,lr,root⟩ := diagonal_zero (B := fun p => A*B p) hk row col
  have ke : (k:ℝ) < 1 := by exact_mod_cast hk
  let K : ℝ≥0 := ⟨2/(1-k),by positivity⟩
  have pk : 0 < K := by change 0 < (2:ℝ)/(1-k); positivity
  have big : 1 ≤ (K : ℝ) := by
    change 1 ≤ (2:ℝ)/(1-k)
    rw [le_div_iff₀ (by positivity)]
    linarith [k.coe_nonneg]
  have sm : 8192 * (K:ℝ) * γ ≤ η := small.trans (min_le_left _ _)
  have cap : 8192 * (K:ℝ) * γ ≤ 1 := small.trans (min_le_right _ _)
  have le : γ ≤ η := by linarith [le_mul_of_one_le_left pg.le big]
  have center {x : ℝ} (hx : x ∈ retained η 3) : x ∈ retained γ 3 :=
    fun j pj l => (div_le_div_of_nonneg_right le (by positivity)).trans (hx j pj l)
  let f := fun u => (u + -r u)/2
  let g := fun u => (u + r u)/2
  have nf : LipschitzWith k (fun u => -r u) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    simpa only [dist_neg_neg] using lr.dist_le_mul u v
  obtain ⟨mf,lf,af⟩ := diagonal_component (K := K) hk nf rfl
  obtain ⟨mg,lg,ag⟩ := diagonal_component (K := K) hk lr rfl
  have eq := (root a ⟨center ha,by simp [pd.le]⟩ b
    ⟨center hb,by simp [pd.le]⟩).mp (by simp [zero])
  have fa : f (a+b) = a := by unfold f; rw [eq]; ring
  have gb : g (a+b) = b := by unfold g; rw [eq]; ring
  filter_upwards [simultaneous_three hp ha hb pk pg sm cap
    (by exact_mod_cast big) fa gb lf lg af ag,
    (eventually_lt_nhds pd).filter_mono nhdsWithin_le_nhds] with h good hh
  have get (u : ℝ) (hu : |u-(a+b)| < h) (x : f u ∈ retained γ 3)
      (y : g u ∈ retained γ 3) :
      |f u-a| < h ∧ |g u-b| < h ∧ ThreeMatched γ δ a b B (f u) (g u) := by
    have near {F : ℝ → ℝ} {z : ℝ} (e : F (a+b) = z) (l : LipschitzWith 1 F) :
        |F u-z| < h := by
      rw [← e,← Real.dist_eq]
      exact (show dist (F u) (F (a+b)) ≤ dist u (a+b) by simpa using l.dist_le_mul u (a+b)).trans_lt
        (by rwa [Real.dist_eq])
    have xf := near fa lf
    have yg := near gb lg
    have xs : f u ∈ threeWindow γ δ a := ⟨x,(xf.trans hh).le⟩
    have ys : g u ∈ threeWindow γ δ b := ⟨y,(yg.trans hh).le⟩
    have z : B (f u,g u) = 0 := by
      apply (mul_eq_zero.mp ((root _ xs _ ys).mpr ?_)).resolve_left pa.ne'
      rw [show f u + g u = u by unfold f g; ring]
      unfold g f
      ring
    refine ⟨xf,yg,⟨xs,ys⟩,retained_irrational pg x,
      retained_irrational pg y,z,?_,?_⟩
    · intro v hv zv
      have rv := (root _ xs v hv).mp (by simp [zv])
      have e : f (f u + v) = f u := by
        change (f u + v + -r (f u + v))/2 = f u
        rw [rv]
        ring
      have := mf.injective e
      unfold f at this
      unfold g
      linarith
    obtain ⟨θ,pθ,_,sides⟩ := retained_three_sides pg y
    refine ⟨min θ (γ/2),lt_min pθ (half_pos pg),(min_le_right _ _).trans_lt
      (half_lt_self pg),?_⟩
    have weak {z : ℝ} (hz : z ∈ retained θ 3) : z ∈ retained (min θ (γ/2)) 3 :=
      fun j pj l => (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans (hz j pj l)
    intro r pr
    obtain ⟨⟨v,hv,dv⟩,⟨w,hw,dw⟩⟩ := sides r pr
    exact ⟨⟨v,hv,weak dv⟩,⟨w,hw,weak dw⟩⟩
  obtain ⟨⟨u,hu,x,y⟩,⟨v,hv,w,z⟩⟩ := good
  obtain ⟨du,eu,mu⟩ := get u (by rw [abs_lt]; constructor <;> linarith [hu.1,hu.2]) x y
  obtain ⟨dv,ev,mv⟩ := get v (by rw [abs_lt]; constructor <;> linarith [hv.1,hv.2]) w z
  refine ⟨⟨f u,⟨fa ▸ mf hu.1,?_⟩,g u,⟨gb ▸ mg hu.1,?_⟩,mu⟩,
    ⟨f v,⟨?_,fa ▸ mf hv.2⟩,g v,⟨?_,gb ▸ mg hv.2⟩,mv⟩⟩
  all_goals linarith [(abs_lt.mp du).2,(abs_lt.mp eu).2,(abs_lt.mp dv).1,(abs_lt.mp ev).1]

end PlasmaLean.Circular.CoilControl
