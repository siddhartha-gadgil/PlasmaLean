/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularFrameReference
public import PlasmaLean.Design.CircularIterationSchedule

/-! # A fixed complex neighbourhood of the reference graph and a shrinking sequence of strips -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

def width (b σ : ℝ) (n : ℕ) := b + 6*cut σ n

theorem width_next (b σ : ℝ) (n : ℕ) :
    width b σ (n+1) = width b σ n - 3*cut σ n := by
  unfold width
  rw [cut_succ]
  ring

structure Trial (P : Angles → Angles) (X : ℂ → Angles) (q : Angles → ℂ)
    (H I : ℝ → ℝ) (Ω γ M w d ε : ℝ) : Prop where
  hol : ∀ z : ℂ, |z.im| < w → DifferentiableAt ℂ X z
  real : ∀ t : ℝ, RealPair (X t)
  periods : Periods P X q
  close : ∀ z : ℂ, |z.im| < w → ‖X z - embedPoint (H z.re,I z.re)‖ ≤ d
  slope : ∀ z : ℂ, |z.im| < w → ‖deriv X z - embedPoint (deriv H z.re,deriv I z.re)‖ ≤ d
  small : ∀ z : ℂ, |z.im| < w → ‖residual P X Ω z‖ ≤ γ*ε/(2*M^4)

variable {P : Angles → Angles} {X : ℂ → Angles} {q : Angles → ℂ}
  {H I : ℝ → ℝ} {Ω γ M w d ε : ℝ}

theorem Trial.near (h : Trial P X q H I Ω γ M w d ε) (pw : 0 < w) :
    CloseGraph X H I d := by
  constructor
  · intro t
    simpa using h.close t (by simpa using pw)
  · intro t
    simpa using h.slope t (by simpa using pw)

theorem Trial.weaken (h : Trial P X q H I Ω γ M w d ε) {D : ℝ} (hd : d ≤ D) :
    Trial P X q H I Ω γ M w D ε :=
  { h with
    close := fun z hz => (h.close z hz).trans hd
    slope := fun z hz => (h.slope z hz).trans hd }

structure Scheme (P : Angles → Angles) (q : Angles → ℂ) (H I : ℝ → ℝ)
    (Ω γ M K J R N b σ e a d : ℝ) : Prop where
  ref : Reference P H I N
  pb : 0 < b
  ps : 0 < σ
  unit : σ ≤ 1
  pe : 0 ≤ e
  pa : 0 < a
  pad : a ≤ d
  margin : d ≤ 1/4
  radius : a ≤ R
  err : nextCost M K N J * e ≤ σ^8/1024
  move : radiusCost M K * e ≤ a*σ^5/2
  uniform : ∀ (Y : ℂ → Angles) (v E : ℝ), b ≤ v → v ≤ b+6*σ → 0 ≤ E →
    Trial P Y q H I Ω γ M v d E →
    StepData P Y q Ω v M K γ E J R ∧ Reality P Y q

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
