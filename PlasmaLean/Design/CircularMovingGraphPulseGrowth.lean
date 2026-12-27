/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Conditional finite-time estimate for a lower bounded potential energy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Real Set

private theorem pulse_slope {Λ m v d F : ℝ} (pΛ : 0 ≤ Λ) (pm : 0 ≤ m) (pv : 0 ≤ v)
    (slope : d ≤ 2 * √(m*v)) (control : v + Λ*m ≤ F) :
    2*Λ*d ≤ 2*√Λ*F := by
  have young : 2 * √Λ * √(m*v) ≤ v + Λ*m := by
    rw [mul_assoc,← Real.sqrt_mul pΛ,← mul_assoc Λ,Real.sqrt_mul (mul_nonneg pΛ pm)]
    nlinarith only [sq_nonneg (√(Λ*m) - √v),Real.sq_sqrt (mul_nonneg pΛ pm),Real.sq_sqrt pv]
  calc
    _ ≤ 2*Λ*(2*√(m*v)) := mul_le_mul_of_nonneg_left slope (by positivity)
    _ = 2*√Λ*(2*√Λ*√(m*v)) := by
      rw [show 2*√Λ*(2*√Λ*√(m*v)) = 2*(√Λ)^2*(2*√(m*v)) by ring,Real.sq_sqrt pΛ]
    _ ≤ _ := mul_le_mul_of_nonneg_left (young.trans control) (by positivity)

/-- Here m and v denote the displacement and velocity mass squares.
Conservation and the derivative estimate are hypotheses on a given path.
Only continuity of m is required at the endpoints, and Λ may be zero. -/
theorem pulse_growth {Λ E T : ℝ} {m v Q : ℝ → ℝ} (pΛ : 0 ≤ Λ)
    (pm : ∀ t ∈ Icc 0 T, 0 ≤ m t) (pv : ∀ t ∈ Icc 0 T, 0 ≤ v t)
    (conserved : ∀ t ∈ Icc 0 T, v t + Q t = E)
    (lower : ∀ t ∈ Icc 0 T, -Λ * m t ≤ Q t)
    (cm : ContinuousOn m (Icc 0 T))
    (dm : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ m t)
    (slope : ∀ t ∈ Ioo 0 T, deriv m t ≤ 2 * √(m t * v t)) :
    ∀ t ∈ Icc 0 T, v t + Λ * m t ≤ E + 2*Λ*m t ∧
      E + 2*Λ*m t ≤ Real.exp (2*√Λ*t) * (E + 2*Λ*m 0) := by
  let a := 2*√Λ
  let F (t : ℝ) := E + 2*Λ*m t
  let G (t : ℝ) := Real.exp (-(a*t)) * F t
  have control (t : ℝ) (ht : t ∈ Icc 0 T) : v t + Λ * m t ≤ F t := by
    unfold F
    linarith only [conserved t ht,lower t ht]
  have derivG (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt G (Real.exp (-(a*t)) * (2*Λ*deriv m t - a*F t)) t := by
    have e := (((hasDerivAt_id' t).const_mul a).neg).exp
    have b := (((dm t ht).hasDerivAt.const_mul (2*Λ)).const_add E)
    convert e.mul b using 1
    simp only [F,Pi.neg_apply]
    ring
  have ant : AntitoneOn G (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · have cf : ContinuousOn F (Icc 0 T) := continuousOn_const.add (continuousOn_const.mul cm)
      exact (Real.continuous_exp.comp (show Continuous (fun t : ℝ => -(a*t)) from
        (continuous_const.mul continuous_id).neg)).continuousOn.mul cf
    · rw [interior_Icc]
      exact fun t ht => (derivG t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have hi := Ioo_subset_Icc_self ht
      rw [(derivG t ht).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr
        (pulse_slope pΛ (pm t hi) (pv t hi) (slope t ht) (control t hi)))
  intro t ht
  refine ⟨control t ht,?_⟩
  have b := ant (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  have w := mul_le_mul_of_nonneg_left b (exp_pos (a*t)).le
  simpa only [G,← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul,
    mul_zero,neg_zero,add_zero] using w

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
