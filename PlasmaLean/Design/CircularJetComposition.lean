/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJetAlgebra
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Composition with a smooth scalar function -/

public section
namespace PlasmaLean.Circular.Construction.Flow.CircleEquation
open Set Real

variable {n l : ℕ} {d A B : ℝ} {f g : ℝ → ℝ} {U : Set ℝ}

theorem Jet.comp (a : Jet n 0 d A f) (hd : 1 ≤ d) (ha : 1 ≤ A)
    (op : IsOpen U) (mem : range f ⊆ U) (cg : ContDiffOn ℝ n g U) (hb : 0 ≤ B)
    (bg : ∀ i : ℕ, i ≤ n → ∀ y ∈ U, ‖iteratedDeriv i g y‖ ≤ B) :
    Jet n 0 d (n.factorial * B * A^n) (g ∘ f) := by
  refine ⟨cg.comp_contDiff a.smooth (fun x => mem (mem_range_self x)),
    fun t => congrArg g (a.period t),?_⟩
  intro j hj t
  rw [Nat.sub_zero,← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hd0 : 0 ≤ d := by linarith
  have ha0 : 0 ≤ A := by linarith
  have h := norm_iteratedFDeriv_comp_le' mem op.uniqueDiffOn cg a.smooth
    (by exact_mod_cast hj : (j : WithTop ℕ∞) ≤ n) t (C := B) (D := A*d)
  refine (h ?_ ?_).trans ?_
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen i op (mem (mem_range_self t)),
      norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact bg i (hi.trans hj) _ (mem (mem_range_self t))
  · intro i hi hij
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,mul_pow]
    have H := a.bound i (hij.trans hj) t
    rw [Nat.sub_zero] at H
    exact H.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ ha (by omega)) (by positivity))
  · rw [mul_pow,← mul_assoc]
    gcongr

theorem Jet.deriv (a : Jet (n+1) (l+1) d A f) :
    Jet n l d A (_root_.deriv f) := by
  refine ⟨(by simpa only [Nat.cast_succ] using
    (show ContDiff ℝ ((n : WithTop ℕ∞) + 1) f by simpa using a.smooth).deriv'),?_,?_⟩
  · intro x
    rw [← deriv_comp_add_const]
    simp_rw [a.period _]
  · intro j hj t
    have b := a.bound (j+1) (by omega) t
    rwa [iteratedDeriv_succ', Nat.add_sub_add_right] at b

private theorem reserve_le (ha : 1 ≤ A) (hb : 0 ≤ B) (n l : ℕ) :
    B ≤ n.factorial * B * A^n * 2^(n*l) := by
  have h : (1:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  calc
    B = 1 * B * 1 * 1 := by ring
    _ ≤ _ := by
      have : 0 ≤ A := by linarith
      gcongr
      · exact one_le_pow₀ ha
      · exact one_le_pow₀ (by norm_num)

theorem Jet.comp_reserve (a : Jet n l d A f) (hd : 1 ≤ d) (ha : 1 ≤ A)
    (op : IsOpen U) (mem : range f ⊆ U) (cg : ContDiffOn ℝ n g U) (hb : 0 ≤ B)
    (bg : ∀ i : ℕ, i ≤ n → ∀ y ∈ U, ‖iteratedDeriv i g y‖ ≤ B) :
    Jet n l d (n.factorial * B * A^n * 2^(n*l)) (g ∘ f) := by
  induction l generalizing n g with
  | zero => simpa using a.comp hd ha op mem cg hb bg
  | succ l ih =>
    refine ⟨cg.comp_contDiff a.smooth (fun x => mem (mem_range_self x)),
      fun t => congrArg g (a.period t),?_⟩
    intro j hj t
    cases j with
    | zero =>
      simpa using (bg 0 (Nat.zero_le n) _ (mem (mem_range_self t))).trans
        (reserve_le ha hb n (l+1))
    | succ j =>
      cases n with
      | zero => omega
      | succ n =>
        have a' : Jet n l d A f := by
          refine ⟨a.smooth.of_le (by simp),a.period,?_⟩
          intro i hi x
          refine (a.bound i (by omega) x).trans ?_
          have := a.nonneg
          gcongr
          omega
        have b : ContDiffOn ℝ n (_root_.deriv g) U :=
          cg.deriv_of_isOpen op (by simp)
        have c := ih a' b (by
          intro i hi x hx
          rw [← iteratedDeriv_succ']
          exact bg (i+1) (by omega) x hx)
        have eq : _root_.deriv (g ∘ f) =
            fun x => _root_.deriv g (f x) * _root_.deriv f x := by
          funext x
          have df := a.smooth.differentiable (by simp) x
          have dg := (cg.contDiffAt (op.mem_nhds (mem (mem_range_self x)))).differentiableAt
            (by simp)
          exact (dg.hasDerivAt.comp x df.hasDerivAt).deriv
        rw [iteratedDeriv_succ',eq,Nat.add_sub_add_right]
        refine ((c.mul a.deriv hd).bound j (by omega) t).trans ?_
        have ha0 : 0 ≤ A := a.nonneg
        have hd0 : 0 ≤ d := by linarith
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc
          _ = (n.factorial:ℝ) * B * A^(n+1) * 2^(n*(l+1)) := by
            rw [Nat.mul_succ,pow_add,pow_succ A]
            ring
          _ ≤ _ := by gcongr <;> norm_num

end PlasmaLean.Circular.Construction.Flow.CircleEquation
