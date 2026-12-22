/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallGraphSide

/-! # Selecting an outward height without a twist bound -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open CoilControl

/-- The frequency domain includes the unperturbed winding. -/
def wallFrequencies (a γ d : ℝ) : Set ℝ :=
  insert a (retained γ 3 ∩ Ioo (a-d) (a+d))

theorem wall_selection {a η : ℝ} (hp : 0 < η) (ha : a ∈ retained η 3) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∀ d h : ℝ, 0 < d → 0 < h →
      ∀ c : ℝ → ℝ → ℝ,
      (∀ b ∈ wallFrequencies a γ d, c b 0 = a-b) →
      (∀ b ∈ wallFrequencies a γ d, ContinuousOn (c b) (Icc 0 h)) →
      ContinuousWithinAt (fun b => c b h) (wallFrequencies a γ d) a →
      ∃ b ∈ wallFrequencies a γ d, Irrational b ∧ ∃ r ∈ Ioc 0 h, c b r = 0 := by
  obtain ⟨γ,pg,lg,pick⟩ := retained_three_sides hp ha
  refine ⟨γ,pg,lg,?_⟩
  intro d h pd ph c start cont atH
  by_cases z : c a h = 0
  · exact ⟨a,mem_insert _ _,retained_irrational hp ha,h,⟨ph,le_rfl⟩,z⟩
  obtain ⟨δ,pos,near⟩ := Metric.continuousWithinAt_iff.mp atH _ (abs_pos.mpr z)
  have cross : ∃ b ∈ retained γ 3, b ∈ Ioo (a-d) (a+d) ∧ b ≠ a ∧
      ((a-b ≤ 0 ∧ 0 ≤ c b h) ∨ (c b h ≤ 0 ∧ 0 ≤ a-b)) := by
    obtain ⟨right,left⟩ := pick (min d δ) (lt_min pd pos)
    have ld := min_le_left d δ
    have ls := min_le_right d δ
    rcases lt_or_gt_of_ne z with neg|pos'
    · obtain ⟨b,⟨l,r⟩,hb⟩ := left
      have m : b ∈ Ioo (a-d) (a+d) := ⟨by linarith,by linarith⟩
      have w := near (x := b) (Or.inr ⟨hb,m⟩)
        (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
      simp only [Real.dist_eq,abs_of_neg neg,abs_lt] at w
      exact ⟨b,hb,m,r.ne,Or.inr ⟨by linarith [w.2],by linarith⟩⟩
    · obtain ⟨b,⟨l,r⟩,hb⟩ := right
      have m : b ∈ Ioo (a-d) (a+d) := ⟨by linarith,by linarith⟩
      have w := near (x := b) (Or.inr ⟨hb,m⟩)
        (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
      simp only [Real.dist_eq,abs_of_pos pos',abs_lt] at w
      exact ⟨b,hb,m,l.ne',Or.inl ⟨by linarith,by linarith [w.1]⟩⟩
  obtain ⟨b,hb,m,ne,sign⟩ := cross
  have mem : b ∈ wallFrequencies a γ d := Or.inr ⟨hb,m⟩
  rw [← start b mem] at sign
  have hit : (0:ℝ) ∈ c b '' Icc 0 h :=
    sign.elim (fun s => intermediate_value_Icc ph.le (cont b mem) s)
      (fun s => intermediate_value_Icc' ph.le (cont b mem) s)
  obtain ⟨r,⟨l,u⟩,e⟩ := hit
  refine ⟨b,mem,retained_irrational pg hb,r,⟨l.lt_of_ne ?_,u⟩,e⟩
  rintro rfl
  exact ne (sub_eq_zero.mp ((start b mem).symm.trans e)).symm

end Persist

end PlasmaLean.Circular.Construction.Flow
