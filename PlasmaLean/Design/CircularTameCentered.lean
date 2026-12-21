/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCenteredRegular
public import PlasmaLean.Design.CircularQuantitative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-! # Uniform derivative bounds for the centered multiplier equation

Differentiating the forcing costs no additional divisor estimate until
the final step. There the bounded Fourier solution differs from the
derivative by a constant controlled at a stationary point.
-/

public section
namespace PlasmaLean.Circular.Construction.Flow.CircleEquation
open Real

/-- A single constant works at every positive derivative order, with a
loss of three derivatives of the forcing. -/
theorem tame_centered {τ : ℝ} (ht : τ ≠ 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ {s r μ m M : ℝ} {f v : ℝ → ℝ},
      GoodFrequency τ s r → s ≠ 0 → 1/4 ≤ μ → Centered s (shift τ s r) μ m f v →
      ∀ j : ℕ, 0 < j → ContDiff ℝ (↑(j+3 : ℕ)) f →
      (∀ t, ‖iteratedDeriv (j+3) f t‖ ≤ M) → ∀ t, ‖iteratedDeriv j v t‖ ≤ K*M := by
  obtain ⟨K,hK,solve⟩ := quantitative_solver ht
  refine ⟨2*K,by positivity,?_⟩
  intro s r μ m M f v hf hs hμ h j
  induction j generalizing m f v with
  | zero => intro hj; exact False.elim (Nat.lt_irrefl _ hj)
  | succ j ih =>
    intro hj cf bound t
    rw [show j.succ + 3 = (j+3)+1 by omega,Nat.cast_add,Nat.cast_one] at cf
    have cd : ContDiff ℝ (↑(j+3 : ℕ)) (deriv f) := cf.deriv'
    have cd3 : ContDiff ℝ 3 (deriv f) :=
      cd.of_le (by exact_mod_cast (show 3 ≤ j+3 by omega))
    have pd : Function.Periodic (deriv f) (2*π) := by
      intro x
      rw [← deriv_comp_add_const,show (fun t => f (t+2*π)) = f from funext (h.forcing_periodic hs)]
    have bd (x : ℝ) : ‖iteratedDeriv (j+3) (deriv f) x‖ ≤ M := by
      rw [← iteratedDeriv_succ',show j+3+1 = j.succ+3 by omega]
      exact bound x
    rcases Nat.eq_zero_or_pos j with rfl|hj'
    · have b (x : ℝ) : ‖deriv (deriv (deriv (deriv f))) x‖ ≤ M := by
        simpa only [Nat.zero_add,iteratedDeriv_succ',iteratedDeriv_zero] using bd x
      obtain ⟨a,w,_,hw,bw⟩ := solve hf hs hμ cd3 pd b
      obtain ⟨c,hc⟩ := h.lift_deriv hw hf ht hs hμ (cf.differentiable (by simp))
      have eq : v 0 = v (2*π) := by simpa using (h.2.1 0).symm
      obtain ⟨x,_,hx⟩ := exists_deriv_eq_zero (by positivity : 0 < 2*π) h.1.continuousOn eq
      rw [(hc x).deriv,sub_eq_zero] at hx
      rw [iteratedDeriv_one,(hc t).deriv,← hx,Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by linarith [bw t,bw x])
    · obtain ⟨a,data⟩ := smooth_fourier τ cd3 pd
      obtain ⟨w,cw,pw,ew⟩ := data.solve hf ht hs hμ
      have hw : Centered s (shift τ s r) μ a (deriv f) w := ⟨cw,pw,ew⟩
      obtain ⟨c,hc⟩ := h.lift_deriv hw hf ht hs hμ (cf.differentiable (by simp))
      have eq : deriv v = fun x => -c + w x := by
        funext x
        rw [(hc x).deriv,sub_eq_neg_add]
      rw [iteratedDeriv_succ',eq,iteratedDeriv_const_add hj']
      exact ih hw hj' cd bd t

end PlasmaLean.Circular.Construction.Flow.CircleEquation
