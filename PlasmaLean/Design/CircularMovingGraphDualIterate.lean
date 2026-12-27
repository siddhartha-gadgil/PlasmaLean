/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphDualFlight

/-! # Duality over successive flights with a final partial leg -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Liouville.ReversibleFlow

open Set MeasureTheory Lorentz Fields

variable {B : Vec3 → Vec3} {φ : ℝ → Phase → Phase} {k : ℝ}
  {U : Set Space} {w : ℝ → ENNReal} {g f : Phase → ENNReal}
  (r : ReversibleFlow k B φ)

include r

theorem measurable_backward_iterate (op : IsOpen U) (h : ℝ) (n : ℕ) (hf : Measurable f) :
    Measurable ((fairFlip ∘ backwardLeg φ U h)^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact measurable_fairFlip (r.measurable_backwardLeg op h ih)

theorem measurable_forward_iterate (op : IsOpen U) (h : ℝ) (n : ℕ) (hg : Measurable g) :
    Measurable ((killedLeg φ U h ∘ fairFlip)^[n] g) := by
  induction n with
  | zero => exact hg
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact r.measurable_killedLeg op h (measurable_fairFlip ih)

theorem dual_iterate (hw : Measurable w) (op : IsOpen U) (h : ℝ) (n : ℕ)
    (hg : Measurable g) (hf : Measurable f) :
    (∫⁻ z, g z * (fairFlip ∘ backwardLeg φ U h)^[n] f z ∂ensemble w) =
      ∫⁻ z, (killedLeg φ U h ∘ fairFlip)^[n] g z * f z ∂ensemble w := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply' (fairFlip ∘ backwardLeg φ U h),
      Function.iterate_succ_apply (killedLeg φ U h ∘ fairFlip),Function.comp_apply]
    have m := r.measurable_backward_iterate op h n hf
    have s := measurable_fairFlip hg
    exact (dual_flip hw hg (r.measurable_backwardLeg op h m)).trans
      ((r.dual_leg hw op h s m).trans (ih (r.measurable_killedLeg op h s)))

/-- On observables start with the last partial leg. Each earlier step
then averages the observable over both velocity signs after transport. -/
theorem dual_partial (hw : Measurable w) (op : IsOpen U) (h t : ℝ) (n : ℕ)
    (hg : Measurable g) :
    (∫⁻ z, g z * backwardLeg φ U t ((fairFlip ∘ backwardLeg φ U h)^[n] 1) z ∂ensemble w) =
      ∫⁻ z, (killedLeg φ U h ∘ fairFlip)^[n] (killedLeg φ U t g) z ∂ensemble w := by
  have mf : Measurable (1 : Phase → ENNReal) := measurable_const
  have e := (r.dual_leg hw op t hg (r.measurable_backward_iterate op h n mf)).trans
    (r.dual_iterate hw op h n (r.measurable_killedLeg op t hg) mf)
  simpa only [Pi.one_apply,mul_one] using e

end PlasmaLean.Circular.Liouville.ReversibleFlow
