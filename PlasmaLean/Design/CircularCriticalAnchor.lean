/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSlack

/-! # A critical point common to all dominated lifts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}

open Fields Forms Contract
open scoped RealInnerProductSpace

variable {A : (ℝ × ℝ) → (ℝ × ℝ →L[ℝ] Space)} {F H : ℝ × ℝ → ℝ}
variable {S : Set (ℝ × ℝ)}


variable {q : ℝ × ℝ} {m δ : ℝ}

def CriticalAnchor (A : ℝ × ℝ → ℝ × ℝ →L[ℝ] Space) (m : ℝ) (q : ℝ × ℝ) : Prop :=
  ∀ F, PeriodLift A m F → ∀ δ : ℝ, 0 < δ → ¬ Slack A F δ q

private theorem improve_period {I : Type} (s : Finset I) (ne : s.Nonempty)
    {F : I → ℝ × ℝ → ℝ} {d : I → ℝ}
    (h : ∀ i, PeriodLift A m (F i)) (pos : ∀ i, 0 < d i)
    (cover : ∀ q, ∃ i ∈ s, Slack A (F i) (d i) q) : ∃ l, m < l ∧ Allowed A l := by
  classical
  obtain ⟨j,hj,min⟩ := s.exists_min_image d ne
  have np : (0:ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr ne
  let G := fun q : ℝ × ℝ => ((∑ i ∈ s, F i q) + d j * q.2) / s.card
  refine ⟨m + d j * (2*π) / s.card,lt_add_of_pos_right _ (by have := pos j; positivity),
    G,?_,?_,?_⟩
  · apply dominated_of_local
    intro q
    obtain ⟨i,hi,U,hu,b⟩ := cover q
    refine ⟨U,hu,?_⟩
    intro x hx y hy M hm
    have up (k) (_hk : k ∈ s) : F k y - F k x + (if k = i then d j * (y.2-x.2) else 0) ≤ M := by
      split
      · subst k
        have e := (b x hx y hy).trans (hm x (left_mem_segment ℝ x y))
        have le : y.2 - x.2 ≤ ‖y-x‖ := (le_abs_self _).trans (by
          rw [Prod.norm_def]
          exact (Real.norm_eq_abs _).symm.le.trans (le_max_right _ _))
        have a := mul_le_mul le (min i hi) (pos j).le (norm_nonneg _)
        linarith
      · rw [add_zero]
        exact (h k).1 x y M hm
    have sum := Finset.sum_le_sum up
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at sum
    simp only [Finset.sum_ite_eq',hi,↓reduceIte] at sum
    unfold G
    rw [← sub_div,div_le_iff₀ np]
    linarith
  · intro x t
    have e (i) := (h i).2.1 x t
    simp only [G,e]
  · intro x t
    have e (i) := (h i).2.2 x t
    simp only [G,e,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    field_simp
    ring

theorem critical_anchor (px : ∀ x t, A (x+2*π,t) = A (x,t))
    (pt : ∀ x t, A (x,t+2*π) = A (x,t)) (best : IsGreatest {l | Allowed A l} m) :
    ∃ q, CriticalAnchor A m q := by
  classical
  by_contra! none
  unfold CriticalAnchor at none
  push Not at none
  choose F h d pos slack using none
  let Q := Icc (0:ℝ) (2*π) ×ˢ Icc (0:ℝ) (2*π)
  let U := fun i => {q | Slack A (F i) (d i) q}
  have cp : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  obtain ⟨s,cov⟩ := cp.elim_finite_subcover U (fun i => Slack.open_set _ _ _)
    (fun x _ => mem_iUnion.mpr ⟨x,slack x⟩)
  have full (q : ℝ × ℝ) : ∃ i ∈ s, Slack A (F i) (d i) q := by
    rcases q with ⟨x,t⟩
    obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos x 0
    obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos t 0
    rw [zero_add] at hk hn
    obtain ⟨i,hi,mem⟩ := mem_iUnion₂.mp (cov (a := (x-k • (2*π),t-n • (2*π)))
      ⟨Ico_subset_Icc_self hk,Ico_subset_Icc_self hn⟩)
    refine ⟨i,hi,?_⟩
    rw [← (h i).grid_slack px pt (d i) x t (-k) (-n),neg_smul,neg_smul,
      ← sub_eq_add_neg,← sub_eq_add_neg]
    exact mem
  obtain ⟨i,hi,_⟩ := full 0
  obtain ⟨l,lt,al⟩ := improve_period s ⟨i,hi⟩ h pos full
  exact lt.not_ge (best.2 al)

end PlasmaLean.Circular.Construction.Flow
