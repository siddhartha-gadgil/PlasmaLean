/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularShearReal
public import PlasmaLean.Design.CircularShearMean

/-! # Uniform shear bounds for every sufficiently close trial -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

variable {P : Angles → Angles} {X : ℂ → Angles} {q : Angles → ℂ} {Ω b M : ℝ}
variable {τ s r d e γ J R : ℝ} {E : Plane → Plane}

structure Tube (P : Angles → Angles) (X : ℂ → Angles) (q : Angles → ℂ)
    (Ω b M γ J R : ℝ) : Prop extends Geometry P X q Ω b M where
  pj : 0 ≤ J
  pr : 0 < R
  dq : ∀ z : ℂ, |z.im| < b → DifferentiableAt ℂ q (X z)
  tube : ∀ z : ℂ, |z.im| < b → ∀ y ∈ Metric.closedBall (X z) R,
    DifferentiableAt ℂ P y ∧ DifferentiableAt ℂ (fderiv ℂ P) y ∧
      ‖fderiv ℂ (fderiv ℂ P) y‖ ≤ γ*J

theorem Tube.mean (h : Tube P X q Ω b M γ J R) (pb : 0 < b)
    {c : ℝ} (ht : τ ≠ 0)
    (bd : ∀ t : ℝ, c ≤ Real.sign τ * (torsion P X q Ω t).re) :
    c ≤ ‖avg (torsion P X q Ω)‖ := by
  have dp := fun z hz => (h.tube z hz _ (Metric.mem_closedBall_self h.pr.le)).2.1
  apply shear_mean
  · apply continuous_iff_continuousAt.mpr
    intro t
    exact (h.torsion_hol h.dq dp (z := t) (by simp [pb])).continuousAt.comp
      Complex.continuous_ofReal.continuousAt
  · rcases lt_or_gt_of_ne ht with neg|pos
    · right
      intro t
      have v := bd t
      rw [Real.sign_of_neg neg] at v
      linarith
    · left
      simpa [Real.sign_of_pos pos] using bd

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
