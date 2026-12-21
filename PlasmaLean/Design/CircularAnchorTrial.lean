/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPressureRegularity

/-! # Local tests for coverage of the critical set -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Fields Forms Contract
open scoped RealInnerProductSpace


variable {A : ℝ × ℝ → ℝ × ℝ →L[ℝ] Space} {F G : ℝ × ℝ → ℝ}
variable {c C D r ε : ℝ} {q : ℝ × ℝ}

variable {m l : ℝ} {S : Set (ℝ × ℝ)}

/-- Local domination of the trial is only needed away from the exceptional set. -/
def SafeAt (A : ℝ × ℝ → ℝ × ℝ →L[ℝ] Space) (G : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : Prop :=
  ∃ U ∈ 𝓝 q, ∀ x ∈ U, ∀ y ∈ U, ∀ M : ℝ,
    (∀ z ∈ segment ℝ x y, ‖A z (y-x)‖ ≤ M) → G y - G x ≤ M

private theorem mix_trial {I : Type} (s : Finset I) (ne : s.Nonempty)
    {H : I → ℝ × ℝ → ℝ} {d : I → ℝ}
    (h : ∀ i, PeriodLift A m (H i)) (pos : ∀ i, 0 < d i)
    (cover : ∀ q ∈ S, ∃ i ∈ s, Slack A (H i) (d i) q)
    (safe : ∀ q ∉ S, SafeAt A G q) {L : NNReal} (lg : LipschitzWith L G)
    (gx : ∀ x t, G (x+2*π,t) = G (x,t)) (gt : ∀ x t, G (x,t+2*π) = G (x,t)+l)
    (ml : m < l) : ∃ a, m < a ∧ Allowed A a := by
  classical
  obtain ⟨j,hj,mn⟩ := s.exists_min_image d ne
  let b := d j / ((L:ℝ)+1)
  have pb : 0 < b := by unfold b; have := pos j; positivity
  have np : (0:ℝ) < s.card+b := by positivity
  let W := fun q => ((∑ i ∈ s, H i q) + b * G q) / (s.card+b)
  refine ⟨(s.card*m+b*l)/(s.card+b), (lt_div_iff₀ np).mpr (by nlinarith [mul_pos pb (sub_pos.mpr ml)]),
    W,?_,?_,?_⟩
  · apply dominated_of_local
    intro q
    by_cases mem : q ∈ S
    · obtain ⟨i,hi,U,hu,e⟩ := cover q mem
      refine ⟨U,hu,?_⟩
      intro x hx y hy M hm
      have up (k) (_hk : k ∈ s) : H k y - H k x +
          (if k = i then b*(G y-G x) else 0) ≤ M := by
        split
        · subst k
          have u := (e x hx y hy).trans (hm x (left_mem_segment ℝ x y))
          have g := lg.dist_le_mul y x
          rw [Real.dist_eq,dist_eq_norm] at g
          have mb : b*((L:ℝ)+1) = d j := div_mul_cancel₀ _ (by positivity)
          have a := mul_le_mul_of_nonneg_right (mn i hi) (norm_nonneg (y-x))
          rw [← mb] at a
          linarith [mul_le_mul_of_nonneg_left ((le_abs_self _).trans g) pb.le,
            mul_nonneg pb.le (norm_nonneg (y-x))]
        · rw [add_zero]
          exact (h k).1 x y M hm
      have sum := Finset.sum_le_sum up
      rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at sum
      simp only [Finset.sum_ite_eq',hi,↓reduceIte] at sum
      unfold W
      rw [← sub_div,div_le_iff₀ np]
      have mp := (norm_nonneg _).trans (hm x (left_mem_segment ℝ x y))
      linarith [mul_nonneg pb.le mp]
    obtain ⟨U,hu,e⟩ := safe q mem
    refine ⟨U,hu,?_⟩
    intro x hx y hy M hm
    have sum := Finset.sum_le_sum (s := s) (fun i _ => (h i).1 x y M hm)
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at sum
    unfold W
    rw [← sub_div,div_le_iff₀ np]
    linarith [mul_le_mul_of_nonneg_left (e x hx y hy M hm) pb.le]
  · intro x t
    have e (i) := (h i).2.1 x t
    simp only [W,e,gx]
  · intro x t
    have e (i) := (h i).2.2 x t
    simp only [W,e,gt,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    ring

theorem anchor_trial (px : ∀ x t, A (x+2*π,t) = A (x,t))
    (pt : ∀ x t, A (x,t+2*π) = A (x,t)) (best : IsGreatest {a | Allowed A a} m)
    (cl : IsClosed S) (sx : ∀ x t, (x+2*π,t) ∈ S ↔ (x,t) ∈ S)
    (st : ∀ x t, (x,t+2*π) ∈ S ↔ (x,t) ∈ S)
    (safe : ∀ q ∉ S, SafeAt A G q) {L : NNReal} (lg : LipschitzWith L G)
    (gx : ∀ x t, G (x+2*π,t) = G (x,t)) (gt : ∀ x t, G (x,t+2*π) = G (x,t)+l)
    (ml : m < l) : ∃ q ∈ S, CriticalAnchor A m q := by
  classical
  by_contra! none
  have bad (q : S) := none q q.property
  unfold CriticalAnchor at bad
  push Not at bad
  choose H h d pos slack using bad
  let Q := Icc (0:ℝ) (2*π) ×ˢ Icc (0:ℝ) (2*π)
  let U := fun i => {q | Slack A (H i) (d i) q}
  have cp : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  obtain ⟨s,cov⟩ := (cp.inter_right cl).elim_finite_subcover U (fun i => Slack.open_set _ _ _)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx.2⟩,slack ⟨x,hx.2⟩⟩)
  have full (q : ℝ × ℝ) (mem : q ∈ S) : ∃ i ∈ s, Slack A (H i) (d i) q := by
    rcases q with ⟨x,t⟩
    obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos x 0
    obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos t 0
    rw [zero_add] at hk hn
    have ex : Function.Periodic (fun a => (a,t-n • (2*π)) ∈ S) (2*π) :=
      fun a => propext (sx a _)
    have et : Function.Periodic (fun b => (x,b) ∈ S) (2*π) := fun b => propext (st x b)
    have red : (x-k • (2*π),t-n • (2*π)) ∈ S :=
      Eq.mpr ((ex.sub_zsmul_eq (x := x) k).trans (et.sub_zsmul_eq (x := t) n)) mem
    obtain ⟨i,hi,hs⟩ := mem_iUnion₂.mp (cov
      ⟨⟨Ico_subset_Icc_self hk,Ico_subset_Icc_self hn⟩,red⟩)
    refine ⟨i,hi,?_⟩
    rw [← (h i).grid_slack px pt (d i) x t (-k) (-n),neg_smul,neg_smul,
      ← sub_eq_add_neg,← sub_eq_add_neg]
    exact hs
  by_cases ne : S.Nonempty
  · obtain ⟨q,hq⟩ := ne
    obtain ⟨i,hi,_⟩ := full q hq
    obtain ⟨a,lt,al⟩ := mix_trial s ⟨i,hi⟩ h pos full safe lg gx gt ml
    exact lt.not_ge (best.2 al)
  exact ml.not_ge (best.2 ⟨G,dominated_of_local (fun q => safe q (fun hq => ne ⟨q,hq⟩)),gx,gt⟩)

end PlasmaLean.Circular.Construction.Flow
