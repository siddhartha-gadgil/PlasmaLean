/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingCorrections

/-! # One centered solution with simultaneous bounds at all derivative orders -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace CircleEquation

private theorem third_max {f : ℝ → ℝ} (cf : ContDiff ℝ 3 f)
    (pf : Function.Periodic f (2*π)) :
    ∃ x, ∀ y, ‖deriv (deriv (deriv f)) y‖ ≤ ‖deriv (deriv (deriv f)) x‖ := by
  have pd {g : ℝ → ℝ} (pg : Function.Periodic g (2*π)) :
      Function.Periodic (deriv g) (2*π) := by
    intro t
    rw [← deriv_comp_add_const,show (fun u => g (u+2*π)) = g from funext pg]
  have p := pd (pd (pd pf))
  have c : Continuous (deriv (deriv (deriv f))) := by
    simpa only [iteratedDeriv_succ',iteratedDeriv_zero] using
      cf.continuous_iteratedDeriv 3 (by norm_num)
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr two_pi_pos.le)
    c.norm.continuousOn
  refine ⟨x,?_⟩
  intro y
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos y 0
  rw [zero_add] at hn
  rw [← p.sub_zsmul_eq (x := y) n]
  exact hx (Ico_subset_Icc_self hn)

theorem tame_solver {τ : ℝ} (ht : τ ≠ 0) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {s r μ : ℝ} {f : ℝ → ℝ}, GoodFrequency τ s r → s ≠ 0 →
      1/4 ≤ μ → ContDiff ℝ 3 f → Function.Periodic f (2*π) →
      ∃ (m : ℝ) (v : ℝ → ℝ), FourierData τ f m ∧ Centered s (shift τ s r) μ m f v ∧
        ∀ j : ℕ, ContDiff ℝ (↑(j+3 : ℕ)) f → ∀ M : ℝ,
          (∀ t, ‖iteratedDeriv (j+3) f t‖ ≤ M) → ∀ t, ‖iteratedDeriv j v t‖ ≤ K*M := by
  obtain ⟨A,hA,solve⟩ := quantitative_solver ht
  obtain ⟨B,_,high⟩ := tame_centered ht
  refine ⟨max 1 (max A B),le_max_left _ _,?_⟩
  intro s r μ f hf hs hμ cf pf
  obtain ⟨x,hx⟩ := third_max cf pf
  obtain ⟨m,v,data,hv,b⟩ := solve hf hs hμ cf pf hx
  refine ⟨m,v,data,hv,?_⟩
  intro j cj M bound t
  have hm := (norm_nonneg _).trans (bound x)
  rcases Nat.eq_zero_or_pos j with rfl|hj
  · have h : ‖deriv (deriv (deriv f)) x‖ ≤ M := by
      simpa only [Nat.zero_add,iteratedDeriv_succ',iteratedDeriv_zero] using bound x
    rw [iteratedDeriv_zero,Real.norm_eq_abs]
    exact (b t).trans (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) h
      (norm_nonneg _) (by positivity))
  exact (high hf hs hμ hv j hj cj bound t).trans
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hm)

end CircleEquation
end PlasmaLean.Circular.Construction.Flow
