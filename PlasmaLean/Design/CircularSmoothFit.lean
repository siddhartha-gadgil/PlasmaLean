/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSmoothMoment

/-! # Scalar and lifted approximation estimates on the wider strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

structure ScalarFit (f : ℝ → ℝ) (C δ : ℝ) (n : ℕ) (X : ℂ → ℂ) : Prop where
  hol : Differentiable ℂ X
  real : ∀ t : ℝ, (X t).im = 0
  per : Function.Periodic X (2*π)
  close : ∀ z : ℂ, |z.im| < 32*mesh n → ‖X z - (f z.re : ℂ)‖ ≤ δ
  slope : ∀ z : ℂ, |z.im| < 32*mesh n → ‖deriv X z - ((deriv f z.re : ℝ) : ℂ)‖ ≤ δ
  error : ∀ t : ℝ, ‖X t - (f t : ℂ)‖ ≤ C * mesh n ^ 12

structure GraphFit {τ s r : ℝ} {E : Plane → Plane} (g : InvariantGraph τ s r E)
    (C δ : ℝ) (n : ℕ) (X : ℂ → Angles) : Prop where
  hol : Differentiable ℂ X
  real : ∀ t : ℝ, RealPair (X t)
  per : ∀ z, X (z+2*π) = X z + ((2*π,0):Angles)
  close : ∀ z : ℂ, |z.im| < 32*mesh n → ‖X z - embedPoint (g.X z.re)‖ ≤ δ
  slope : ∀ z : ℂ, |z.im| < 32*mesh n →
    ‖deriv X z - embedPoint (deriv g.H z.re,deriv (fun t => r+g.V t) z.re)‖ ≤ δ
  error : ∀ t : ℝ, ‖X t - embedPoint (g.X t)‖ ≤ C * mesh n ^ 12

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
