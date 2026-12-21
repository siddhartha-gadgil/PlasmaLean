/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Circular.BouncePhase
public import PlasmaLean.Theory.Circular.PhaseClock
import Mathlib.Tactic.Linarith

/-! # Full zero-drift bounces in physical time, including both mirror crossings -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular
open Set Real

/-- For unit mass and magnetic moment, f is the energy minus the
field strength and w is arclength per unit angle. -/
def PeriodicBounce (f w : ℝ → ℝ) (l r : ℝ) : Prop :=
  ∃ (T τ : ℝ) (q v : ℝ → ℝ), 0 < τ ∧ τ < T ∧
    Function.Periodic q T ∧ Function.Periodic v T ∧
    q 0 = l ∧ v 0 = 0 ∧ q τ = r ∧ v τ = 0 ∧
    (∀ t ∈ Ioo 0 τ, 0 < v t) ∧ (∀ t ∈ Ioo τ T, v t < 0) ∧
    ∀ t, q t ∈ Icc l r ∧ 0 < w (q t) ∧ v t^2/2 = f (q t) ∧
      HasDerivAt q (v t / w (q t)) t ∧ HasDerivAt v (deriv f (q t)/w (q t)) t

theorem periodic_bounce_integral {l r : ℝ} {g w f : ℝ → ℝ} (lt : l < r)
    (eq : ∀ x, f x = (x-l)*(r-x)*g x) (cg : ∀ x ∈ Icc l r, DifferentiableAt ℝ g x)
    (pg : ∀ x ∈ Icc l r, 0 < g x) (cw : ContinuousOn w (Icc l r))
    (pw : ∀ x ∈ Icc l r, 0 < w x) :
  ∃ (T τ : ℝ) (q v : ℝ → ℝ), 0 < τ ∧ τ < T ∧
    T = (∫ u in 0..2*π, phaseClock l r g w u) ∧
    Function.Periodic q T ∧ Function.Periodic v T ∧
    q 0 = l ∧ v 0 = 0 ∧ q τ = r ∧ v τ = 0 ∧
    (∀ t ∈ Ioo 0 τ, 0 < v t) ∧ (∀ t ∈ Ioo τ T, v t < 0) ∧
    ∀ t, q t ∈ Icc l r ∧ 0 < w (q t) ∧ v t^2/2 = f (q t) ∧
      HasDerivAt q (v t / w (q t)) t ∧ HasDerivAt v (deriv f (q t)/w (q t)) t := by
  let D := phaseClock l r g w
  let A := phaseAngle l r
  let V := phaseVelocity l r g
  have am (t : ℝ) : A t ∈ Icc l r := phase_mem lt t
  have ac : Continuous A := by unfold A phaseAngle; fun_prop
  have ap : Function.Periodic A (2*π) := by
    intro t; simp [A,phaseAngle]
  have vp : Function.Periodic V (2*π) := by
    intro t; simp [V,phaseVelocity,phaseAngle]
  have dc : Continuous D := by
    have h : ContinuousOn g (Icc l r) := fun x hx => (cg x hx).continuousAt.continuousWithinAt
    have co : Continuous (g ∘ A) := h.comp_continuous ac am
    have den : Continuous (fun t => Real.sqrt (2*g (A t))) :=
      Real.continuous_sqrt.comp (continuous_const.mul co)
    exact (cw.comp_continuous ac am).div den fun t =>
      (sqrt_pos.mpr (mul_pos (by norm_num) (pg _ (am t)))).ne'
  have dp : Function.Periodic D (2*π) := by
    intro t; simp [D,phaseClock,phaseAngle]
  have pos (t : ℝ) : 0 < D t := (phase_orbit lt eq cg pg pw t).1
  obtain ⟨T,u,hper,hT,h0,mono,shift,du⟩ := periodic_clock_integral dc dp pos
  have ut : u T = 2*π := by simpa [h0] using shift 0
  have cont : Continuous u := continuous_iff_continuousAt.mpr fun t => (du t).continuousAt
  obtain ⟨τ,_,e⟩ := intermediate_value_Icc hT.le cont.continuousOn
    (show π ∈ Icc (u 0) (u T) from ⟨by rw [h0]; exact pi_pos.le,by rw [ut]; linarith [pi_pos]⟩)
  have left : 0 < τ := mono.lt_iff_lt.mp (by rw [h0,e]; exact pi_pos)
  have right : τ < T := mono.lt_iff_lt.mp (by rw [ut,e]; linarith [pi_pos])
  refine ⟨T,τ,A ∘ u,V ∘ u,left,right,hper,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t; simp only [Function.comp_apply,shift,ap _]
  · intro t; simp only [Function.comp_apply,shift,vp _]
  · simp [A,phaseAngle,h0]; ring
  · simp [V,phaseVelocity,h0]
  · simp [A,phaseAngle,e]; ring
  · simp [V,phaseVelocity,e]
  · intro t ht
    have sn := sin_pos_of_pos_of_lt_pi (h0 ▸ mono ht.1 : 0 < u t) (by rw [← e]; exact mono ht.2)
    exact mul_pos (mul_pos (half_pos (sub_pos.mpr lt)) sn)
      (sqrt_pos.mpr (mul_pos (by norm_num) (pg _ (am _))))
  · intro t ht
    have sn : sin (u t) < 0 := by
      have a := mono ht.1
      have b := mono ht.2
      rw [e] at a
      rw [ut] at b
      have s := sin_pos_of_pos_of_lt_pi (sub_pos.mpr a) (by linarith)
      rwa [sin_sub_pi,neg_pos] at s
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (half_pos (sub_pos.mpr lt)) sn)
      (sqrt_pos.mpr (mul_pos (by norm_num) (pg _ (am _))))
  intro t
  obtain ⟨pd,energy,da,dv⟩ := phase_orbit lt eq cg pg pw (u t)
  refine ⟨am _,pw _ (am _),energy,?_,?_⟩
  · simpa only [D,smul_eq_mul,inv_mul_cancel_left₀ pd.ne'] using! da.scomp t (du t)
  · simpa only [D,smul_eq_mul,inv_mul_cancel_left₀ pd.ne'] using! dv.scomp t (du t)

theorem periodic_bounce {l r : ℝ} {g w f : ℝ → ℝ} (lt : l < r)
    (eq : ∀ x, f x = (x-l)*(r-x)*g x) (cg : ∀ x ∈ Icc l r, DifferentiableAt ℝ g x)
    (pg : ∀ x ∈ Icc l r, 0 < g x) (cw : ContinuousOn w (Icc l r))
    (pw : ∀ x ∈ Icc l r, 0 < w x) : PeriodicBounce f w l r := by
  obtain ⟨T,τ,q,v,left,right,_,rest⟩ := periodic_bounce_integral lt eq cg pg cw pw
  exact ⟨T,τ,q,v,left,right,rest⟩

end PlasmaLean.Circular
