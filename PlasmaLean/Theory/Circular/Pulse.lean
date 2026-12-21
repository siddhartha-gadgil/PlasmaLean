/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Circular.Bounce
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Tactic.LinearCombination

/-!
# Finite-time confinement from a transverse first-order Hamiltonian step

No invariant-curve theorem is used. On a working sublevel only the Taylor
remainder along each actual step is needed. The step may overshoot into a
larger chart. The action gap then excludes a first departure.
-/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Pulse
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A small Hamiltonian displacement with a second-order map error changes
the observable by at most a second-order amount. -/
theorem defect {ε D K V L j : ℝ} {h Y : E} (p : E →L[ℝ] ℝ)
    (hD : 0 ≤ D) (hL : 0 ≤ L)
    (tangent : p Y = 0) (linear : ‖p‖ ≤ D) (step : ‖h‖ ≤ V * ε)
    (error : ‖h - ε • Y‖ ≤ K * ε^2)
    (taylor : |j - p h| ≤ L * ‖h‖^2) :
    |j| ≤ (L*V^2 + D*K)*ε^2 := by
  have hlin := (p.le_opNorm (h-ε • Y)).trans
    (mul_le_mul linear error (norm_nonneg _) hD)
  rw [map_sub,map_smul,tangent,smul_zero,sub_zero,Real.norm_eq_abs] at hlin
  have hs := taylor.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) step 2) hL)
  calc
    |j| ≤ |j - p h| + |p h| := by simpa using abs_add_le (j-p h) (p h)
    _ ≤ _ := by linarith

/-- A step model on the smaller working set. The comparison to the
action threshold is required on the larger chart only. -/
structure Model (F : E → E) (J : E → ℝ) (U W : Set E) (ε D K V L c : ℝ) where
  Y : E → E
  dJ : E → E →L[ℝ] ℝ
  enlarged : MapsTo F U W
  barrier : ∀ x ∈ W, J x < c → x ∈ U
  tangent : ∀ x ∈ U, dJ x (Y x) = 0
  linear : ∀ x ∈ U, ‖dJ x‖ ≤ D
  speed : ∀ x ∈ U, ‖F x-x‖ ≤ V*ε
  error : ∀ x ∈ U, ‖F x-x-ε • Y x‖ ≤ K*ε^2
  taylor : ∀ x ∈ U, |J (F x) - J x - dJ x (F x-x)| ≤ L * ‖F x-x‖^2

variable {F : E → E} {J : E → ℝ} {U W : Set E} {ε D K V L c : ℝ}

/-- A positive action gap pays for every return up to N. No estimates
outside U are used except on the immediate image in W. -/
theorem returns (M : Model F J U W ε D K V L c)
    (hD : 0 ≤ D) (hL : 0 ≤ L) (hK : 0 ≤ K)
    {z : E} (hz : z ∈ U) {N : ℕ}
    (margin : J z + N*((L*V^2 + D*K)*ε^2) < c) :
    ∀ n ≤ N, F^[n] z ∈ U ∧ J (F^[n] z) ≤ J z + n*((L*V^2 + D*K)*ε^2) := by
  intro n hn
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    obtain ⟨inside,bound⟩ := ih (Nat.le_of_succ_le hn)
    let x := F^[n] z
    have h := defect (M.dJ x) hD hL (M.tangent x inside) (M.linear x inside)
      (M.speed x inside) (M.error x inside) (M.taylor x inside)
    have top : J (F x) ≤ J z + ↑(n+1:ℕ)*((L*V^2 + D*K)*ε^2) := by
      rw [Nat.cast_succ,add_mul,one_mul]
      change J x ≤ _ at bound
      linarith [(le_abs_self _).trans h]
    rw [Function.iterate_succ_apply']
    refine ⟨M.barrier _ (M.enlarged inside) (top.trans_lt ?_),top⟩
    exact lt_of_le_of_lt (add_le_add_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity)) _) margin


/-- Explicit Euler step for planar rotation. This intentionally drifts outward. -/
def exampleStep (ε : ℝ) (z : ℂ) : ℂ := z + ε • (Complex.I*z)

/-- Nonvacuous instance where the step budget is useful and unbounded iteration
would fail. The model uses the actual quadratic observable and its linear part. -/
def exampleModel (hε : 0 ≤ ε) :
    Model (exampleStep ε) (fun z => ‖z‖^2) {z | ‖z‖ < 1} univ ε 2 0 1 1 1 where
  Y z := Complex.I*z
  dJ z := (2:ℝ) • innerSL ℝ z
  enlarged _ _ := trivial
  barrier x _ h := by
    change ‖x‖^2 < 1 at h
    change ‖x‖ < 1
    nlinarith
  tangent z _ := by
    have h := norm_add_sq_real z (Complex.I*z)
    rw [← one_add_mul, norm_mul, mul_pow, norm_mul, Complex.norm_I, one_mul] at h
    have hI : ‖(1:ℂ)+Complex.I‖^2 = 2 := by
      rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
      norm_num
    rw [hI] at h
    simp only [smul_apply,innerSL_apply_apply,smul_eq_mul]
    linarith
  linear z hz := by
    change ‖z‖ < 1 at hz
    rw [norm_smul,innerSL_apply_norm,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    linarith
  speed z hz := by
    change ‖z‖ < 1 at hz
    rw [exampleStep, add_sub_cancel_left, norm_smul,Real.norm_eq_abs, abs_of_nonneg hε,
      norm_mul, Complex.norm_I, one_mul, one_mul]
    exact mul_le_of_le_one_right hε hz.le
  error z _ := by simp [exampleStep]
  taylor z _ := by
    simp only [exampleStep,add_sub_cancel_left,norm_add_sq_real,
      smul_apply,innerSL_apply_apply,smul_eq_mul,one_mul]
    rw [add_sub_right_comm,add_sub_cancel_left,add_sub_cancel_left,abs_of_nonneg (sq_nonneg _)]

/-- For drift parameter 1/100 all starts of radius at most 1/2 remain
in the open unit disk for at least 7000 steps in the example. -/
theorem example_horizon {z : ℂ} (hz : ‖z‖ ≤ 1/2) (n : ℕ) (hn : n ≤ 7000) :
    ‖(exampleStep (1/100))^[n] z‖ < 1 := by
  have h0 : z ∈ {u : ℂ | ‖u‖ < 1} := show ‖z‖ < 1 by linarith
  have h := returns (exampleModel (show (0:ℝ) ≤ 1/100 by norm_num))
    (by norm_num) (by norm_num) le_rfl h0 (N := 7000)
    (by norm_num; nlinarith [norm_nonneg z]) n hn
  exact h.1

end PlasmaLean.Circular.Pulse
