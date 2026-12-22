/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapPencil

/-! # Selecting a period zero by separate slopes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval NNReal

theorem pencil_match {γ δ a b D C r R l L m M : ℝ} {B : ℝ × ℝ → ℝ}
    (hp : 0 < γ) (hg : γ ≤ 2) (ha : a ∈ retained γ 3) (hb : b ∈ retained γ 3)
    (pd : 0 < δ) (zero : B (a,b) = 0)
    (p : 0 < D) (small : C*D < r)
    (hl : 0 < l) (hL : 0 < L) (hm : 0 < m) (hM : 0 < M)
    (row : ∀ y ∈ retainedWindow γ δ b,
      PencilFamily D C r R (fun x => B (x,y)) (retainedWindow γ δ a))
    (col : ∀ x ∈ retainedWindow γ δ a, ∃ H V : ℝ × ℝ → ℝ → ℝ,
      ∃ G : ∀ y ∈ retainedWindow γ δ b, TiltGraph H V l L y (B (x,y)),
        ∀ y (hy : y ∈ retainedWindow γ δ b) z (hz : z ∈ retainedWindow γ δ b), y < z →
          TiltGraph.Curvature (G y hy) (G z hz) m M) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      (∃ x ∈ Ioo a (a+h), ∃ y ∈ Ioo b (b+h), Matched γ δ a b B x y) ∧
      (∃ x ∈ Ioo (a-h) a, ∃ y ∈ Ioo (b-h) b, Matched γ δ a b B x y) := by
  let u := min (r-C*D) (1/(M*L^2))
  let v := max u (max (R+C*D) (1/(m*l^2)))
  have pu : 0 < u := lt_min (sub_pos.mpr small) (by positivity)
  have uv : u ≤ v := le_max_left _ _
  have pv := pu.trans_le uv
  let A := 1/v
  have pa : 0 < A := by unfold A; positivity
  have av : A*v = 1 := one_div_mul_cancel pv.ne'
  let k : ℝ≥0 := ⟨1-A*u,sub_nonneg.mpr ((mul_le_mul_of_nonneg_left uv pa.le).trans_eq av)⟩
  have hk : k < 1 := by change 1-A*u < 1; linarith [mul_pos pa pu]
  have lo {x : ℝ} (hx : u ≤ x) : 1-(k:ℝ) ≤ A*x := by
    change 1-(1-A*u) ≤ A*x
    linarith [mul_le_mul_of_nonneg_left hx pa.le]
  have hi {x : ℝ} (hx : x ≤ v) : A*x ≤ 1+(k:ℝ) :=
    ((mul_le_mul_of_nonneg_left hx pa.le).trans_eq av).trans (le_add_of_nonneg_right k.coe_nonneg)
  apply separate_match hp hg ha hb pd pa hk zero
  · intro y hy
    simpa only [mul_neg] using ((row y hy).decreasing p).normalize pa
      (lo (min_le_left _ _)) (hi ((le_max_left _ _).trans (le_max_right _ _)))
  intro x hx
  obtain ⟨H,V,G,curv⟩ := col x hx
  exact (graph_increasing (B := fun y => B (x,y)) hl hL hm hM G curv).normalize pa
    (lo (min_le_right _ _)) (hi ((le_max_right _ _).trans (le_max_right _ _)))

end PlasmaLean.Circular.CoilControl
