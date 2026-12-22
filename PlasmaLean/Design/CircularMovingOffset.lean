/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGaugeMatch

/-! # Selecting a prescribed relative circulation in the straight gauge -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval NNReal
open Newton

theorem target_match {η γ δ a b D C r R m M target : ℝ} {B : ℝ × ℝ → ℝ}
    (hp : 0 < η) (ha : a ∈ retained η 3) (hb : b ∈ retained η 3)
    (pg : 0 < γ) (bound : 8192 * threeRatio D C r R (1/2) 2 m M * γ ≤ min η 1)
    (pd : 0 < δ) (zero : B (a,b) = target)
    (p : 0 < D) (small : C*D < r)
    (hm : 0 < m) (hM : 0 < M)
    (row : ∀ y ∈ threeWindow γ δ b,
      PencilFamily D C r R (fun x => B (x,y)) (threeWindow γ δ a))
    (col : ∀ x ∈ threeWindow γ δ a, ∃ (H V : Ham) (U : Domain H V m M),
      ∀ y ∈ threeWindow γ δ b, U.HasPeriod y (B (x,y))) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      (∃ x ∈ Ioo a (a+h), ∃ y ∈ Ioo b (b+h), ThreeMatched γ δ a b (fun p => B p - target) x y) ∧
      (∃ x ∈ Ioo (a-h) a, ∃ y ∈ Ioo (b-h) b, ThreeMatched γ δ a b (fun p => B p - target) x y) := by
  let l : ℝ := 1/2
  let L : ℝ := 2
  have hl : 0 < l := by unfold l; norm_num
  have hL : 0 < L := by unfold L; norm_num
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
  apply three_match hp ha hb pg (by rwa [eq]) pd pa hk (sub_eq_zero.mpr zero)
  · intro y hy
    have h := ((row y hy).decreasing p).normalize pa
      (lo (min_le_left _ _)) (hi ((le_max_left _ _).trans (le_max_right _ _)))
    intro i hi' j hj lt
    specialize h i hi' j hj lt
    constructor <;> linarith
  intro x hx
  obtain ⟨H,V,U,data⟩ := col x hx
  unfold Domain.HasPeriod at data
  choose G ran using data
  have h := (graph_increasing (B := fun y => B (x,y)) hl hL hm hM G
    (fun y hy z hz _ => U.comparison (X := G y hy) (Y := G z hz) (ran y hy) (ran z hz))).normalize pa
    (lo (min_le_right _ _)) (hi ((le_max_right _ _).trans (le_max_right _ _)))
  intro i hi' j hj lt
  specialize h i hi' j hj lt
  constructor <;> linarith

end PlasmaLean.Circular.CoilControl
