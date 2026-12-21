/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularConjugacy

/-! # Removing the action translation of an analytic circle -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Real CircleEquation

def AnalyticCircle (τ s r : ℝ) (E : Plane → Plane) : Prop :=
  ∃ (H : ℝ ≃ₜ ℝ) (V : ℝ → ℝ) (c : ℝ), StrictMono H ∧
    AnalyticOnNhd ℝ (fun t => (H t,r+V t)) univ ∧ Continuous V ∧
    (∀ t, H (t+2*π) = H t + 2*π) ∧ Function.Periodic V (2*π) ∧
    (∀ t, |V t| ≤ 1) ∧ ∀ t,
      let x := (H t,r + V t)
      (H (t + shift τ s r) - (t + shift τ s r)) - (H t - t) =
        s^2 * (τ * V t + (E x).1) ∧
      V (t + shift τ s r) - V t = s^2 * ((E x).2 - c)

theorem AnalyticCircle.invariant {τ s r : ℝ} {E : Plane → Plane}
    (h : AnalyticCircle τ s r E) (hf : GoodFrequency τ s r)
    (hit : MeetsGraphs 1 5 (twistStep τ s E)) :
    ∃ X I : ℝ → ℝ, AnalyticOnNhd ℝ (fun t => (X t,I t)) univ ∧ StrictMono X ∧
      (∀ t, X (t+2*π) = X t+2*π) ∧ Function.Periodic I (2*π) ∧
      (∀ t, I t ∈ Icc 1 5) ∧ ∀ t,
        twistStep τ s E (X t,I t) = (X (t+shift τ s r),I (t+shift τ s r)) := by
  obtain ⟨H,V,c,mono,an,cv,per,pv,b,eq⟩ := h
  let I := fun t => r + V t
  have pi : Function.Periodic I (2*π) := fun t => congrArg (r + ·) (pv t)
  have inside (t) : I t ∈ Icc 1 5 := by
    obtain ⟨lo,hi⟩ := abs_le.mp (b t)
    unfold I
    exact ⟨by linarith [hf.1.1],by linarith [hf.1.2]⟩
  have step (t) : twistStep τ s E (H t,I t) =
      (H (t+shift τ s r),I (t+shift τ s r) + s^2*c) := by
    obtain ⟨a,v⟩ := eq t
    apply Prod.ext
    · simp only [twistStep,I,shift] at a ⊢
      linarith
    · simp only [twistStep,I]
      linarith
  let f := I ∘ H.symm
  have fx (t) : f (H t) = I t := by simp [f]
  have shift_zero : s^2*c = 0 := by
    apply hit.no_translation (f := f) (by unfold f I; fun_prop) _ (fun x => inside (H.symm x))
    · intro x
      obtain ⟨t,rfl⟩ := H.surjective x
      rw [fx,step]
      exact congrArg (· + s^2*c) (fx _).symm
    · intro x
      obtain ⟨t,rfl⟩ := H.surjective x
      rw [← per,fx,fx,pi t]
  exact ⟨H,I,an,mono,per,pi,inside,fun t => by rw [step,shift_zero,add_zero]⟩

end PlasmaLean.Circular.Construction.Flow
