/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularDropMeasure
public import PlasmaLean.Design.CircularDropZero
public import PlasmaLean.Design.CircularDropJet
public import PlasmaLean.Design.CircularGapPeriod

/-! # Selecting a measurable family of zero-period pressure drops -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

/-- The analytic family need only supply the desired conclusion at
retained zeros. The extension in frequency enters the scalar proof alone. -/
theorem select_drop {a γ : ℝ} {b : ℝ → ℝ → ℝ} {P : ℝ → ℝ → Prop}
    (hp : 0 < γ) (hg : γ ≤ 2) (ha : a ∈ retained γ 1)
    (data : (∀ᶠ t : ℝ in 𝓝[>] 0, b a t = 0 ∧ P t a) ∨
      ∃ d : DropJet a b, ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ Icc (a-d.r) (a+d.r),
        x ∈ retained (γ/2) 3 → b x t = 0 → P t x) :
    ∃ T : Set ℝ, MeasurableSet T ∧ T ⊆ Ioi 0 ∧
      Tendsto (fun h => (volume (T ∩ Ioc 0 h)).toReal / h) (𝓝[>] 0) (𝓝 1) ∧
      ∀ t ∈ T, ∃ x ∈ retained (γ/2) 3, Irrational x ∧ b x t = 0 ∧ P t x := by
  let s := {t | ¬ ∃ x ∈ retained (γ/2) 3, Irrational x ∧ b x t = 0 ∧ P t x}
  have den : ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝[>] 0,
      volume (s ∩ Ioc 0 h) ≤ ENNReal.ofReal (ε*h) := by
    intro ε he
    rcases data with flat|⟨d,good⟩
    · obtain ⟨r,pr,ok⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp flat
      filter_upwards [(eventually_lt_nhds pr).filter_mono nhdsWithin_le_nhds] with h small
      have emp : s ∩ Ioc 0 h = ∅ := by
        apply eq_empty_of_forall_notMem
        intro t ht
        exact ht.1 ⟨a,retained_mono hp ha (by norm_num),retained_irrational hp ha,
          ok ⟨ht.2.1,ht.2.2.trans_lt small⟩⟩
      simp [emp]
    · obtain ⟨r,pr,ok⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp good
      filter_upwards [d.law.density hp hg ha ε he,
        (eventually_lt_nhds pr).filter_mono nhdsWithin_le_nhds] with h bd small
      refine (measure_mono ?_).trans bd
      intro t ht
      refine ⟨?_,ht.2⟩
      rintro ⟨x,hx,mem,zero⟩
      exact ht.1 ⟨x,mem,retained_irrational (half_pos hp) mem,zero,
        ok ⟨ht.2.1,ht.2.2.trans_lt small⟩ x hx mem zero⟩
  obtain ⟨T,m,sub,lim⟩ := drop_measure den
  exact ⟨T,m,fun _ ht => (sub ht).1,lim,fun _ ht => not_not.mp (sub ht).2⟩

end PlasmaLean.Circular.CoilControl
