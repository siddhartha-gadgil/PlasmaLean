/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularFrameVertical
public import PlasmaLean.Design.CircularFrameRemainder

/-! # The moving frame of an approximate analytic invariant graph -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

def moving (X : ℂ → Angles) (q : Angles → ℂ) (z : ℂ) :=
  basis (deriv X z) (q (X z))

def jac (P : Angles → Angles) (X : ℂ → Angles) (z : ℂ) := fderiv ℂ P (X z)

def forcing (P : Angles → Angles) (X : ℂ → Angles) (q : Angles → ℂ) (Ω : ℝ) (z : ℂ) :=
  components (deriv X (z+Ω)) (q (X (z+Ω))) (residual P X Ω z)

def torsion (P : Angles → Angles) (X : ℂ → Angles) (q : Angles → ℂ) (Ω : ℝ) (z : ℂ) :=
  (jac P X z (transverse (deriv X z) (q (X z)))).1 / (deriv X (z+Ω)).1

structure Geometry (P : Angles → Angles) (X : ℂ → Angles) (q : Angles → ℂ)
    (Ω b M : ℝ) : Prop where
  one : 1 ≤ M
  hol : ∀ z : ℂ, |z.im| < b → DifferentiableAt ℂ X z
  ret : ∀ z : ℂ, |z.im| < b → DifferentiableAt ℂ P (X z)
  regular : ∀ z : ℂ, |z.im| < b → (deriv X z).1 ≠ 0
  nonzero : ∀ z : ℂ, |z.im| < b → q (X z) ≠ 0
  tangent : ∀ z : ℂ, |z.im| < b → ‖deriv X z‖ ≤ M
  density : ∀ z : ℂ, |z.im| < b → ‖q (X z)‖ ≤ M
  angleInv : ∀ z : ℂ, |z.im| < b → ‖(deriv X z).1⁻¹‖ ≤ M
  densityInv : ∀ z : ℂ, |z.im| < b → ‖(q (X z))⁻¹‖ ≤ M
  derivative : ∀ z : ℂ, |z.im| < b → ‖jac P X z‖ ≤ M
  transport : ∀ z : ℂ, |z.im| < b → (jac P X z).det * q (X z) = q (P (X z))
  variation : ∀ z : ℂ, |z.im| < b → ‖q (P (X z)) - q (X (z+Ω))‖ ≤ M * ‖residual P X Ω z‖

variable {P : Angles → Angles} {X : ℂ → Angles} {q : Angles → ℂ} {Ω b M : ℝ}

theorem Geometry.moving_bound (h : Geometry P X q Ω b M) {z : ℂ} (hz : |z.im| < b) :
    ‖moving X q z‖ ≤ 2*M^2 :=
  basis_norm h.one (h.tangent z hz) (h.density z hz) (h.angleInv z hz)

theorem Geometry.forcing_bound (h : Geometry P X q Ω b M) {z : ℂ} (hz : |z.im| < b) :
    ‖forcing P X q Ω z‖ ≤ 2*M^4 * ‖residual P X Ω z‖ := by
  have hy : |(z+(Ω:ℂ)).im| < b := by simpa using hz
  exact components_norm h.one (h.tangent _ hy) (h.angleInv _ hy) (h.densityInv _ hy) _

theorem Geometry.vertical (h : Geometry P X q Ω b M) {w : ℝ} (pw : 0 < w) (le : w ≤ b) :
    Vertical (moving X q) w (M^4) := by
  apply vertical_basis (U := deriv X) (q := q ∘ X) pw h.one
  · exact fun z hz => h.regular z (hz.trans_le le)
  · exact fun z hz => h.nonzero z (hz.trans_le le)
  · exact fun z hz => h.tangent z (hz.trans_le le)
  · exact fun z hz => h.density z (hz.trans_le le)
  · exact fun z hz => h.angleInv z (hz.trans_le le)
  · exact fun z hz => h.densityInv z (hz.trans_le le)

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
