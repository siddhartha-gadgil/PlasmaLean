/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapDensity
public import PlasmaLean.Design.CircularGapAvoid
public import PlasmaLean.Design.CircularGapSlope

/-! # Simultaneously retained frequencies on both sides of a period zero -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval

variable {a b γ : ℝ} {m n : ℕ}

theorem simultaneous (hp : 0 < γ) (hg : γ ≤ 2) (ha : a ∈ retained γ m)
    (hb : b ∈ retained γ m) (mn : m+2 ≤ n)
    {g : ℝ → ℝ} (eq : g a = b) (lip : LipschitzWith 2 g) (anti : AntilipschitzWith 2 g) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      (∃ x ∈ Ioo a (a+h), x ∈ retained (γ/2) n ∧ g x ∈ retained (γ/2) n) ∧
      (∃ x ∈ Ioo (a-h) a, x ∈ retained (γ/2) n ∧ g x ∈ retained (γ/2) n) := by
  have lim : Tendsto (fun h : ℝ => 2*h) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have ct : Continuous (fun h : ℝ => 2*h) := by fun_prop
      simpa using (ct.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact mul_pos two_pos hh
  filter_upwards [gap_density hp hg ha mn (show (0:ℝ) < 1/10 by norm_num),
    lim.eventually (gap_density hp hg hb mn (show (0:ℝ) < 1/10 by norm_num)),
    self_mem_nhdsWithin] with h e₁ e₂ ph
  rw [one_div,inv_mul_eq_div] at e₁ e₂
  obtain ⟨⟨x,hx,u,v⟩,⟨y,hy,w,z⟩⟩ := avoid_gaps (a := a) ph e₁ e₂ anti
  have good (t : ℝ) (ht : |t-a| ≤ h) (e : t ∉ discarded a h (γ/2) n)
      (d : g t ∉ discarded b (2*h) (γ/2) n) :
      t ∈ retained (γ/2) n ∧ g t ∈ retained (γ/2) n := by
    have q : |g t-b| ≤ 2*h := by
      have k := lip.dist_le_mul t a
      rw [eq,Real.dist_eq,Real.dist_eq] at k
      exact (show |g t-b| ≤ 2*|t-a| by simpa using k).trans (by linarith)
    exact ⟨Classical.byContradiction fun bad => e ⟨ht,bad⟩, Classical.byContradiction fun bad => d ⟨q,bad⟩⟩
  exact ⟨⟨x,hx,good x (abs_le.mpr (by constructor <;> linarith [hx.1,hx.2])) u v⟩,
    ⟨y,hy,good y (abs_le.mpr (by constructor <;> linarith [hy.1,hy.2])) w z⟩⟩

theorem retained_sides (hp : 0 < γ) (hg : γ ≤ 2) (ha : a ∈ retained γ m) (mn : m+2 ≤ n) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, (∃ x ∈ Ioo a (a+h), x ∈ retained (γ/2) n) ∧
      (∃ x ∈ Ioo (a-h) a, x ∈ retained (γ/2) n) := by
  have e := simultaneous hp hg ha ha mn (g := id) rfl
    (LipschitzWith.of_dist_le_mul fun x y => by simp; linarith [dist_nonneg (x := x) (y := y)])
    (AntilipschitzWith.of_le_mul_dist fun x y => by simp; linarith [dist_nonneg (x := x) (y := y)])
  simpa using e

end PlasmaLean.Circular.CoilControl
