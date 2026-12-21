/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStage

/-! # The smoothed correction preserves the required defect bound -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace CircleEquation

open Schedule
variable {τ s r δ ε c b : ℝ} {E : Plane → Plane} {k : ℕ} {Y W : ℝ → Plane}
  {ξ h : ℝ → ℝ}

structure Controlled (M : ℝ) (f : ℝ → Plane) : Prop where
  smooth : ContDiff ℝ (↑(256+2 : ℕ)) f
  period : Function.Periodic f (2*π)
  high : ∀ t, ‖iteratedDeriv (256+2) f t‖ ≤ M

def tailConstant := (uniform_tail 256).choose

theorem Controlled.tail {M : ℝ} {f : ℝ → Plane} (h : Controlled M f) :
    TailBound 256 (tailConstant*M) f :=
  (uniform_tail 256).choose_spec.2 h.smooth h.period h.high

/-- The four quantities bounded at a single step. All estimates are
on the input circle and the unsmoothed correction. -/
structure Estimates (τ s r c : ℝ) (E : Plane → Plane) (k : ℕ)
    (Y W : ℝ → Plane) (ξ h : ℝ → ℝ) (b : ℝ) : Prop where
  tangent : ∀ t, HasDerivAt (embed r Y) (W t) t
  frame : FrameStep τ s (shift τ s r) c E (embed r Y) W ξ h b
  small : ∀ t, ‖correction W ξ h t‖ ≤ 1/(k:ℝ)^52
  offset : |b| ≤ 1/(k:ℝ)^52
  residual : Controlled (s^2*(k:ℝ)^276) (defect τ s (shift τ s r) c E (embed r Y))
  vector : Controlled ((k:ℝ)^276) (correction W ξ h)
  linear : Controlled ((k:ℝ)^276) (linearPart τ E (embed r Y) (correction W ξ h))
  cont : Continuous (tangentError (defect τ s (shift τ s r) c E (embed r Y)) ξ)
  product : ∀ t, ‖tangentError (defect τ s (shift τ s r) c E (embed r Y)) ξ t‖ ≤
    s^2*(1/(k:ℝ)^104)

private theorem total_cost {x : ℝ} (hx : 16 ≤ x) (ht : |τ|+ε ≤ x)
    (hk : tailConstant ≤ x) :
    tailConstant*x^276+(|τ|+ε)*(tailConstant*x^276)+tailConstant*x^276 ≤ x^280 := by
  have hp : 0 < tailConstant := (uniform_tail 256).choose_spec.1
  have h : 1 ≤ x := by linarith
  have a : tailConstant*x^276 ≤ x^277 :=
    (mul_le_mul_of_nonneg_right hk (by positivity)).trans_eq (by ring)
  have b : x^277 ≤ x^278 := pow_le_pow_right₀ h (by norm_num)
  have d : (|τ|+ε)*(tailConstant*x^276) ≤ x^278 :=
    (mul_le_mul ht a (by positivity) (by linarith)).trans_eq (by ring)
  have e : 3*x^278 ≤ x^279 :=
    (mul_le_mul_of_nonneg_right (show 3 ≤ x by linarith) (by positivity)).trans_eq (by ring)
  linarith [show x^279 ≤ x^280 from pow_le_pow_right₀ h (by norm_num)]

theorem Estimates.residual_after (a : Estimates τ s r c E k Y W ξ h b)
    (st : Stage τ s r δ E k Y c) (hk : 2^64 ≤ k) (hd : δ ≤ 1/2) (hr : r ∈ Icc 2 4)
    (sm : SmallError 2 ε 1 5 E) (he : ε ∈ Icc 0 1) (ht : |τ|+ε ≤ (k:ℝ))
    (hc : tailConstant ≤ k)
    (bv : ∀ t, ‖(dirichlet (cutoff k)).apply (correction W ξ h) t‖ ≤ 1/(k:ℝ)^49)
    (t : ℝ) :
    ‖defect τ s (shift τ s r) (c+b) E
      (embed r (Y+(dirichlet (cutoff k)).apply (correction W ξ h))) t‖ ≤
      s^2*(1/(nextSize k:ℝ)^64) := by
  let v := (dirichlet (cutoff k)).apply (correction W ξ h)
  have g := growth hk
  have up : 1/(k:ℝ)^49 ≤ 1/(k:ℝ) :=
    one_div_le_one_div_of_le g.pos (le_self_pow₀ (by linarith [g.big]) (by norm_num))
  have act : (embed r Y t + v t).2 ∈ Icc 1 5 := by
    have norm := (norm_add_le (Y t) (v t)).trans (add_le_add (st.size t) ((bv t).trans up))
    have e := (norm_snd_le _).trans norm
    rw [Real.norm_eq_abs,abs_le] at e
    simp only [embed,Prod.snd_add] at e ⊢
    exact ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have tail := a.residual.tail
  rw [mul_left_comm tailConstant] at tail
  have bnd := a.frame.cut_bound sm he.1 a.tangent a.vector.smooth.continuous
    a.linear.smooth.continuous a.cont (st.action hd hr) tail a.vector.tail a.linear.tail
    a.product (cutoff k) act
  have eq : embed r (Y+v) = embed r Y + v := by
    funext x; simp [embed,add_assoc]
  change ‖defect _ _ _ _ _ (embed r (Y+v)) t‖ ≤ _
  rw [eq]
  apply bnd.trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg s)
  rw [cutoff_succ,← show (nextSize k:ℝ)-1 = (cutoff k:ℝ) by rw [← cutoff_succ]; ring]
  exact g.advance (total_cost g.big ht hc) le_rfl (by rw [abs_of_nonneg (norm_nonneg _)]; exact bv t) he.2

end CircleEquation
end PlasmaLean.Circular.Construction.Flow
