/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapPencil
public import PlasmaLean.Design.CircularGapThreeMatch

/-! # Exponent-three matching for a holomorphic pencil of periods -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval NNReal

def threeRatio (D C r R l L m M : ℝ) :=
  let u := min (r-C*D) (1/(M*L^2))
  let v := max u (max (R+C*D) (1/(m*l^2)))
  2*v/u

theorem three_pencil {η γ δ a b D C r R l L m M : ℝ} {B : ℝ × ℝ → ℝ}
    (hp : 0 < η) (ha : a ∈ retained η 3) (hb : b ∈ retained η 3)
    (pg : 0 < γ) (bound : 8192 * threeRatio D C r R l L m M * γ ≤ min η 1)
    (pd : 0 < δ) (zero : B (a,b) = 0)
    (p : 0 < D) (small : C*D < r)
    (hl : 0 < l) (hL : 0 < L) (hm : 0 < m) (hM : 0 < M)
    (row : ∀ y ∈ threeWindow γ δ b,
      PencilFamily D C r R (fun x => B (x,y)) (threeWindow γ δ a))
    (col : ∀ x ∈ threeWindow γ δ a, ∃ H V : ℝ × ℝ → ℝ → ℝ,
      ∃ G : ∀ y ∈ threeWindow γ δ b, TiltGraph H V l L y (B (x,y)),
        ∀ y (hy : y ∈ threeWindow γ δ b) z (hz : z ∈ threeWindow γ δ b), y < z →
          TiltGraph.Curvature (G y hy) (G z hz) m M) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      (∃ x ∈ Ioo a (a+h), ∃ y ∈ Ioo b (b+h), ThreeMatched γ δ a b B x y) ∧
      (∃ x ∈ Ioo (a-h) a, ∃ y ∈ Ioo (b-h) b, ThreeMatched γ δ a b B x y) := by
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
  have eq : 2/(1-(k:ℝ)) = threeRatio D C r R l L m M := by
    change 2/(1-(1-1/v*u)) = 2*v/u
    rw [sub_sub_cancel]
    field_simp
  apply three_match hp ha hb pg (by rwa [eq]) pd pa hk zero
  · intro y hy
    simpa only [mul_neg] using ((row y hy).decreasing p).normalize pa
      (lo (min_le_left _ _)) (hi ((le_max_left _ _).trans (le_max_right _ _)))
  intro x hx
  obtain ⟨H,V,G,curv⟩ := col x hx
  exact (graph_increasing (B := fun y => B (x,y)) hl hL hm hM G curv).normalize pa
    (lo (min_le_right _ _)) (hi ((le_max_right _ _).trans (le_max_right _ _)))

end PlasmaLean.Circular.CoilControl
