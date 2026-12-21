/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStepBounds

/-! # Signs of the frame coefficients on an approximate circle -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.CircleEquation
open Set


variable {τ s r δ ε c : ℝ} {E : Plane → Plane} {k : ℕ} {Y W : ℝ → Plane}

theorem Stage.slope_bound (st : Stage τ s r δ E k Y c) (hd : δ ≤ 1/2)
    (dx : ∀ t, HasDerivAt (embed r Y) (W t) t) (t : ℝ) :
    |slope (W t)| ≤ 2*δ := by
  have dy := ((st.smooth 1).differentiable (by simp) t).hasDerivAt
  have eq := (dx t).unique (((hasDerivAt_id' t).prodMk (hasDerivAt_const t r)).add dy)
  have e := (norm_snd_le _).trans (st.low 1 (by norm_num) t)
  rw [iteratedDeriv_one,Real.norm_eq_abs] at e
  have b : |(W t).2| ≤ δ := by
    rw [eq,Prod.snd_add,zero_add]
    linarith [show (0:ℝ) ≤ 1/k by positivity]
  have pos := st.tangent_lower hd dx t
  rw [slope,abs_div,abs_of_pos (by linarith : 0 < (W t).1),div_le_iff₀ (by linarith)]
  nlinarith [(abs_nonneg (W t).2).trans b]

theorem Stage.moving_signs (st : Stage τ s r δ E k Y c) (hd : δ ≤ 1/2)
    (hd' : 2*δ*(|τ|+1) ≤ 1/8) (he : ε ≤ 1/8) (te : ε < |τ|) (size : |s| ≤ 1)
    (dx : ∀ t, HasDerivAt (embed r Y) (W t) t)
    (bnd : ∀ t, ‖fderiv ℝ E (embed r Y t) up‖ ≤ ε) :
    (∀ x, 0 < multiplier τ s (shift τ s r) E (embed r Y) W x) ∧
    (∀ x, |logFactor τ s (shift τ s r) E (embed r Y) W x| ≤ 1/2) ∧
    (∀ x, 0 < τ * shear τ (shift τ s r) E (embed r Y) W (fun _ => 1) x) := by
  let U := fun t => fderiv ℝ E (embed r Y t) up
  have hu (t : ℝ) : |(U t).1| ≤ ε := (norm_fst_le _).trans (bnd t)
  have aux (t : ℝ) :
      0 < multiplier τ s (shift τ s r) E (embed r Y) W t ∧
      |logFactor τ s (shift τ s r) E (embed r Y) W t| ≤ 1/2 := by
    apply scaled_log size
    simp only [twistColumn,Prod.fst_add,Prod.snd_add,zero_add]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have b : |τ + (U t).1| ≤ |τ|+1 :=
      (abs_add_le _ _).trans (by linarith [hu t])
    have su : |(U t).2| ≤ ε := (norm_snd_le _).trans (bnd t)
    have sl := st.slope_bound hd dx (t+shift τ s r)
    exact (add_le_add su ((mul_le_mul sl b (abs_nonneg _)
      ((abs_nonneg _).trans sl)).trans hd')).trans (by linarith)
  refine ⟨fun t => (aux t).1,fun t => (aux t).2,?_⟩
  intro t
  rw [shear,mul_one,← mul_div_assoc]
  apply div_pos _ (by linarith [st.tangent_lower hd dx (t+shift τ s r)])
  change 0 < τ * (τ + (U t).1)
  have a := (hu t).trans_lt te
  rcases le_total 0 τ with p | p
  · rw [abs_of_nonneg p] at a
    exact mul_pos ((abs_nonneg _).trans_lt a) (by linarith [(abs_lt.mp a).1])
  · rw [abs_of_nonpos p] at a
    exact mul_pos_of_neg_of_neg (by linarith [abs_nonneg (U t).1]) (by linarith [(abs_lt.mp a).2])

end PlasmaLean.Circular.Construction.Flow.CircleEquation
