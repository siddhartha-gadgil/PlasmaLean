/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularClockLift
public import PlasmaLean.Design.CircularPositiveResponse
public import PlasmaLean.Design.CircularCenteredRegular

/-! # A multivalued primitive with unit derivative in magnetic time -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}

open CircleEquation

theorem pressure_primitive_order (n : ℕ) {τ s r : ℝ} (hf : GoodFrequency τ s r) (ht : τ ≠ 0) (hs : s ≠ 0)
    {f : ℝ × ℝ → ℝ} (cf : ContDiff ℝ (↑(n+3 : ℕ)) f)
    (px : ∀ x t, f (x+2*π,t) = f (x,t)) (pt : ∀ x t, f (x,t+2*π) = f (x,t)) :
    let ι := shift τ s r / (2*π)
    ∃ (m : ℝ) (F : ℝ × ℝ → ℝ), ContDiff ℝ n F ∧
      (∀ x t, F (x+2*π,t) = F (x,t)) ∧ (∀ x t, F (x,t+2*π) = F (x,t)+m) ∧
      ∀ x t, HasDerivAt (fun u => F (x+u*ι,t+u)) (f (x,t)) 0 := by
  intro ι
  let h := fun x : ℝ => ∫ u in (0:ℝ)..2*π, f (x+u*ι,u)
  have ch : ContDiff ℝ (↑(n+3 : ℕ)) h :=
    (clock_primitive_order cf ι).comp (f := fun x : ℝ => (x,2*π)) (by fun_prop)
  have hp : Function.Periodic h (2*π) := by
    intro x
    unfold h
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only
    rw [add_right_comm,px]
  obtain ⟨_,_,solve⟩ := tame_solver ht
  obtain ⟨m,v,_,hv,_⟩ := solve (μ := 1) hf hs (by norm_num) (ch.of_le (by exact_mod_cast Nat.le_add_left 3 n)) hp
  have cv := hv.regular_order hf ht hs (by norm_num) n ch
  let V := fun x => v x / s^2
  have cV : ContDiff ℝ n V := cv.div_const _
  have pV : Function.Periodic V (2*π) := fun x => by unfold V; rw [hv.2.1 x]
  have eq (x : ℝ) : V (x+2*π*ι)-V x = h x-m := by
    unfold V
    rw [show 2*π*ι = shift τ s r from mul_div_cancel₀ _ two_pi_pos.ne',← sub_div]
    have a := hv.2.2 x
    rw [one_mul] at a
    rw [a,mul_div_cancel_left₀ _ (pow_ne_zero 2 hs)]
  obtain ⟨F,cF,xF,tF,dF⟩ := clock_lift_order n (cf.of_le (by exact_mod_cast Nat.le_add_right n 3)) px pt cV pV eq
  exact ⟨m,F,cF,xF,tF,dF⟩

theorem pressure_primitive {τ s r : ℝ} (hf : GoodFrequency τ s r) (ht : τ ≠ 0) (hs : s ≠ 0)
    {f : ℝ × ℝ → ℝ} (cf : ContDiff ℝ 17 f) (pos : ∀ q, 0 < f q)
    (px : ∀ x t, f (x+2*π,t) = f (x,t)) (pt : ∀ x t, f (x,t+2*π) = f (x,t)) :
    let ι := shift τ s r / (2*π)
    ∃ (m : ℝ) (F : ℝ × ℝ → ℝ), 0 < m ∧ ContDiff ℝ 11 F ∧
      (∀ x t, F (x+2*π,t) = F (x,t)) ∧ (∀ x t, F (x,t+2*π) = F (x,t)+m) ∧
      ∀ x t, HasDerivAt (fun u => F (x+u*ι,t+u)) (f (x,t)) 0 := by
  intro ι
  let h := fun x : ℝ => ∫ u in (0:ℝ)..2*π, f (x+u*ι,u)
  have ch : ContDiff ℝ 17 h :=
    (clock_primitive cf ι).comp (f := fun x : ℝ => (x,2*π)) (by fun_prop)
  have hp : Function.Periodic h (2*π) := by
    intro x
    unfold h
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only
    rw [add_right_comm,px]
  have ph (x : ℝ) : 0 < h x := by
    apply intervalIntegral.integral_pos two_pi_pos
    · exact (cf.continuous.comp (f := fun u : ℝ => (x+u*ι,u)) (by fun_prop)).continuousOn
    · exact fun u _ => (pos _).le
    · exact ⟨0,left_mem_Icc.mpr two_pi_pos.le,pos _⟩
  obtain ⟨_,_,solve⟩ := tame_solver ht
  obtain ⟨m,v,_,hv,_⟩ := solve (μ := 1) hf hs (by norm_num) (ch.of_le (by norm_num)) hp
  have cv := hv.regular_order hf ht hs (by norm_num) 11 (ch.of_le (by norm_num))
  have pm : 0 < m := by simpa using hv.positive_response hs (by norm_num) ph 0
  let V := fun x => v x / s^2
  have cV : ContDiff ℝ 11 V := cv.div_const _
  have pV : Function.Periodic V (2*π) := fun x => by unfold V; rw [hv.2.1 x]
  have eq (x : ℝ) : V (x+2*π*ι)-V x = h x-m := by
    unfold V
    rw [show 2*π*ι = shift τ s r from mul_div_cancel₀ _ two_pi_pos.ne',← sub_div]
    have a := hv.2.2 x
    rw [one_mul] at a
    rw [a,mul_div_cancel_left₀ _ (pow_ne_zero 2 hs)]
  obtain ⟨F,cF,xF,tF,dF⟩ := clock_lift cf px pt cV pV eq
  exact ⟨m,F,pm,cF,xF,tF,dF⟩

end PlasmaLean.Circular.Construction.Flow
