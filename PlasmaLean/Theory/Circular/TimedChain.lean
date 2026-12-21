/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

/-! # Concatenating finitely many trajectories with matching velocities -/

public section
namespace PlasmaLean.Circular
open Filter Topology Set

/-- Two arcs with matching state and a single-valued velocity can be
joined without losing the derivative at the common endpoint. -/
theorem timed_join {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : E → E → Prop} {T S : ℝ} {f g : ℝ → E} (tp : 0 ≤ T) (sp : 0 ≤ S)
    (matchAt : f T = g 0)
    (hf : ∀ t ∈ Icc 0 T, ∃ v, HasDerivAt f v t ∧ P (f t) v)
    (hg : ∀ t ∈ Icc 0 S, ∃ v, HasDerivAt g v t ∧ P (g t) v)
    (unique : ∀ x v w, P x v → P x w → v = w) :
    ∃ c : ℝ → E, c 0 = f 0 ∧ c (T+S) = g S ∧
      ∀ t ∈ Icc 0 (T+S), ∃ v, HasDerivAt c v t ∧ P (c t) v := by
  let c := fun t => if t ≤ T then f t else g (t-T)
  have left (t : ℝ) (ht : t ≤ T) : c t = f t := ite_eq_left ht
  have right (t : ℝ) (ht : T ≤ t) : c t = g (t-T) := by
    rcases ht.eq_or_lt with rfl | lt
    · rw [left _ le_rfl,sub_self,matchAt]
    · exact ite_eq_right lt.not_ge
  have shift (t : ℝ) (ht : t-T ∈ Icc 0 S) :
      ∃ w, HasDerivAt (fun s => g (s-T)) w t ∧ P (g (t-T)) w := by
    obtain ⟨w,d,p⟩ := hg _ ht
    refine ⟨w,?_,p⟩
    simpa only [one_smul,Function.comp_def] using
      d.scomp t ((hasDerivAt_id' t).sub_const T)
  refine ⟨c,left 0 tp,?_,?_⟩
  · rw [right _ (by linarith),add_sub_cancel_left]
  intro t ht
  rcases lt_trichotomy t T with l|rfl|r
  · obtain ⟨v,d,p⟩ := hf t ⟨ht.1,l.le⟩
    refine ⟨v,d.congr_of_eventuallyEq ?_,by rwa [left _ l.le]⟩
    exact (gt_mem_nhds l : ∀ᶠ y in 𝓝 t, y < T).mono fun y hy => left y hy.le
  · obtain ⟨v,d,p⟩ := hf t ⟨tp,le_rfl⟩
    obtain ⟨w,e,q⟩ := shift t ⟨by simp,by linarith⟩
    have pv : P (c t) v := by rwa [left _ le_rfl]
    have pw : P (c t) w := by rwa [right _ le_rfl]
    obtain rfl := unique (c t) v w pv pw
    refine ⟨v,?_,pv⟩
    have dl : HasDerivWithinAt c v (Iic t) t :=
      d.hasDerivWithinAt.congr left (left t le_rfl)
    have dr : HasDerivWithinAt c v (Ici t) t :=
      e.hasDerivWithinAt.congr right (right t le_rfl)
    simpa only [Iic_union_Ici,hasDerivWithinAt_univ] using dl.union dr
  · obtain ⟨w,e,q⟩ := shift t ⟨sub_nonneg.mpr r.le,by linarith [ht.2]⟩
    refine ⟨w,e.congr_of_eventuallyEq ?_,by rwa [right _ r.le]⟩
    exact (lt_mem_nhds r : ∀ᶠ y in 𝓝 t, T < y).mono fun y hy => right y hy.le

/-- The velocity is single valued on the shared endpoints, so concatenation
preserves the two-sided derivative even at the joining times. -/
theorem timed_chain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℕ → E} {P : E → E → Prop} {δ : ℝ} {N : ℕ}
    (hd : 0 < δ) (hn : 0 < N)
    (steps : ∀ i < N, ∃ T ≥ δ, ∃ γ : ℝ → E, γ 0 = a i ∧ γ T = a (i+1) ∧
      ∀ t ∈ Icc 0 T, ∃ v, HasDerivAt γ v t ∧ P (γ t) v)
    (unique : ∀ x v w, P x v → P x w → v = w) :
    ∃ T ≥ (N:ℝ)*δ, ∃ γ : ℝ → E, γ 0 = a 0 ∧ γ T = a N ∧
      ∀ t ∈ Icc 0 T, ∃ v, HasDerivAt γ v t ∧ P (γ t) v := by
  induction N with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ N ih =>
    by_cases h : N = 0
    · subst N
      simpa using steps 0 hn
    obtain ⟨T,hT,f,f0,fT,hf⟩ := ih (Nat.pos_of_ne_zero h) (fun i hi => steps i (by omega))
    obtain ⟨S,hS,g,g0,gS,hg⟩ := steps N (by omega)
    have tp : 0 ≤ T := le_trans (mul_nonneg (Nat.cast_nonneg _) hd.le) hT
    obtain ⟨c,c0,cs,traj⟩ := timed_join tp (hd.le.trans hS) (fT.trans g0.symm) hf hg unique
    refine ⟨T+S,?_,c,c0.trans f0,cs.trans gS,traj⟩
    rw [Nat.cast_succ,add_mul,one_mul]
    exact add_le_add hT hS

end PlasmaLean.Circular
