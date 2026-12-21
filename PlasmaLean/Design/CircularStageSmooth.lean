/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularStage
public import PlasmaLean.Design.CircularCutBound
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Advancing the regularity bounds of a smoothed circle iteration -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.CircleEquation
open Real Schedule

variable {τ s r δ c b : ℝ} {E : Plane → Plane} {k : ℕ} {Y v : ℝ → Plane}

theorem filtered_bound (hk : 2^64 ≤ k) (cv : Continuous v)
    (pv : Function.Periodic v (2*π)) (size : ∀ t, ‖v t‖ ≤ 1/(k:ℝ)^52) (t : ℝ) :
    ‖(dirichlet (cutoff k)).apply v t‖ ≤ 1/(k:ℝ)^49 := by
  have h := cut_derivative (cutoff k) 0 cv pv size t
  rw [iteratedDeriv_zero,cutoff_succ,zero_add,pow_one] at h
  exact h.trans (growth hk).filtered

/-- The scaled difference commutes exactly with the convolution. -/
theorem Kernel.drift_apply (S : Kernel) (s Ω : ℝ) (cv : Continuous v) :
    drift s Ω (S.apply v) = S.apply (drift s Ω v) := by
  funext t
  have h := S.add (f := fun x => v (x+Ω)) (g := fun x => (-1:ℝ) • v x)
    (by fun_prop) (by fun_prop) t
  rw [S.shifted,S.smul] at h
  simp only [neg_one_smul,← sub_eq_add_neg] at h
  unfold drift
  rw [S.smul,h]

private theorem add_estimate (cy : ∀ j : ℕ, ContDiff ℝ j Y)
    (cv : Continuous v) (pv : Function.Periodic v (2*π))
    {M : ℝ} (size : ∀ t, ‖v t‖ ≤ M) (k j : ℕ) (t : ℝ) :
    ‖iteratedDeriv j (Y+(dirichlet (cutoff k)).apply v) t‖ ≤
      ‖iteratedDeriv j Y t‖ + 3*(nextSize k:ℝ)^(j+1)*M := by
  rw [iteratedDeriv_add (cy j).contDiffAt (smooth_cut cv pv (cutoff k) j).1.contDiffAt]
  have h := cut_derivative (cutoff k) j cv pv size t
  rw [cutoff_succ] at h
  exact (norm_add_le _ _).trans (add_le_add le_rfl h)

/-- Once the residual estimate is established, convolution controls all
remaining bounds for the next stage without any inverse-scale loss. -/
theorem Stage.advance (h : Stage τ s r δ E k Y c) (hk : 2^64 ≤ k) (hd : δ ≤ 1/2)
    (cv : Continuous v) (pv : Function.Periodic v (2*π))
    (size : ∀ t, ‖v t‖ ≤ 1/(k:ℝ)^52)
    (scaled : ∀ t, ‖drift s (shift τ s r) v t‖ ≤ k)
    (hb : |b| ≤ 1/(k:ℝ)^52)
    (res : ∀ t, ‖defect τ s (shift τ s r) (c+b) E
      (embed r (Y+(dirichlet (cutoff k)).apply v)) t‖ ≤ s^2*(1/(nextSize k:ℝ)^64)) :
    Stage τ s r δ E (nextSize k) (Y+(dirichlet (cutoff k)).apply v) (c+b) := by
  have g := growth hk
  have pos := g.pos
  have one : (1:ℝ) ≤ k := by linarith [g.big]
  have small : 1/(k:ℝ)^52 ≤ 1/(k:ℝ)^2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one (by norm_num))
  refine ⟨fun n => (h.smooth n).add (smooth_cut cv pv _ n).1,?_,?_,?_,?_,?_,res⟩
  · intro x
    simp only [Pi.add_apply,h.period x,(smooth_cut cv pv (cutoff k) 0).2 x]
  · intro j hj t
    apply (add_estimate h.smooth cv pv size k j t).trans
    linarith [h.low j hj t,g.low hj,g.increment]
  · exact (abs_add_le _ _).trans (by linarith [h.offset,g.increment])
  · intro j t
    by_cases hj : 12 < j
    case neg =>
      apply (add_estimate h.smooth cv pv size k j t).trans
      rw [Nat.sub_eq_zero_of_le (by omega : j ≤ 12),pow_zero]
      linarith [h.low j (by omega) t,g.low (j := j) (by omega),g.increment,
        show 0 ≤ 1/(nextSize k:ℝ) by positivity]
    exact (add_estimate h.smooth cv pv size k j t).trans
      ((add_le_add (h.high j t) le_rfl).trans (g.embedding j hj))
  · intro j t
    let Ω := shift τ s r
    have eq : drift s Ω (Y+(dirichlet (cutoff k)).apply v) =
        drift s Ω Y + (dirichlet (cutoff k)).apply (drift s Ω v) := by
      rw [← Kernel.drift_apply _ _ _ cv]
      funext x
      simp only [drift,Pi.add_apply,smul_sub,smul_add]
      abel
    have dy (n : ℕ) : ContDiff ℝ n (drift s Ω Y) := by
      have cy := h.smooth n
      unfold drift
      fun_prop
    have dv : Continuous (drift s Ω v) := by unfold drift; fun_prop
    have dp : Function.Periodic (drift s Ω v) (2*π) := by
      intro t
      unfold drift
      rw [add_right_comm t, pv _,pv _]
    rw [eq]
    exact (add_estimate dy dv dp scaled k j t).trans
      ((add_le_add (h.scaled j t) le_rfl).trans (g.high j le_rfl))

end PlasmaLean.Circular.Construction.Flow.CircleEquation
