/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularIterationStep

/-! # Dependent iteration of the analytic graph correction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

variable {P : Angles → Angles} {q : Angles → ℂ} {H I : ℝ → ℝ}
  {τ s r M K J R N b σ e a d : ℝ}

theorem Scheme.run (hf : GoodFrequency τ s r) (ht : τ ≠ 0) (hs : s ≠ 0)
    (h : Scheme P q H I (shift τ s r) (divisorScale τ s) M K J R N b σ e a d)
    {X : ℂ → Angles}
    (start : Trial P X q H I (shift τ s r) (divisorScale τ s) M (b+6*σ) (d-a) e) :
    ∃ Y : ℕ → ℂ → Angles, (∀ n, Trial P (Y n) q H I (shift τ s r) (divisorScale τ s) M
      (width b σ n) (d-cut a n) (targetError e n)) ∧
      ∀ n, ∀ z : ℂ, |z.im| < b → ‖Y (n+1) z-Y n z‖ ≤ cut a n/2 := by
  let State := fun n => {Z : ℂ → Angles // Trial P Z q H I (shift τ s r) (divisorScale τ s) M
    (width b σ n) (d-cut a n) (targetError e n)}
  have go (n : ℕ) (x : State n) : ∃ y : State (n+1),
      ∀ z : ℂ, |z.im| < b → ‖y.val z - x.val z‖ ≤ cut a n/2 := by
    obtain ⟨Y,hy,bd⟩ := h.step hf ht hs n x.val x.property
    exact ⟨⟨Y,hy⟩,bd⟩
  choose f step using go
  let seq : ∀ n, State n := Nat.rec (motive := State)
    ⟨X,by simpa [width,cut,targetError] using start⟩ f
  exact ⟨fun n => (seq n).val,fun n => (seq n).property,fun n => step n (seq n)⟩

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
