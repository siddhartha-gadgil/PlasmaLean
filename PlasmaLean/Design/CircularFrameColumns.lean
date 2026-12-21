/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularFrameGeometry

/-! # Both moving frame columns from the strip defect and the determinant law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

variable {P : Angles → Angles} {X : ℂ → Angles} {q : Angles → ℂ} {Ω b M σ δ : ℝ}

theorem Geometry.frame (h : Geometry P X q Ω b M) (p : 0 < σ) (u : σ ≤ 1)
    (bd : ∀ z : ℂ, |z.im| < b → ‖residual P X Ω z‖ ≤ δ) :
    FrameStep P X (moving X q) (jac P X)
      (fun z => (forcing P X q Ω z).1) (fun z => (forcing P X q Ω z).2)
      (torsion P X q Ω) Ω (b-2*σ) (δ*(3*M^4)/σ) := by
  have pm := h.one
  have sub : b-2*σ ≤ b-σ := by linarith
  have add (z : ℂ) (hz : |z.im| < b-2*σ) : |(z+(Ω:ℂ)).im| < b := by
    simpa using (show |z.im| < b by linarith)
  constructor
  · intro z hz
    have hy := add z hz
    exact (basis_components (h.regular _ hy) (h.nonzero _ hy) _).symm
  · intro z hz
    simp only [moving,basis_first,jac]
    refine (tangent_error p h.hol h.ret bd (hz.trans_le sub)).trans ?_
    have d := (norm_nonneg _).trans (bd z (by linarith))
    exact div_le_div_of_nonneg_right
      (le_mul_of_one_le_right d (by nlinarith [one_le_pow₀ pm (n := 4)])) p.le
  intro z hz
  have hx : |z.im| < b := by linarith
  have hy := add z hz
  have pd := (norm_nonneg _).trans (bd z hx)
  have flux : ‖(jac P X z).det * q (X z) - q (X (z+Ω))‖ ≤ M * (δ/σ) := by
    rw [h.transport z hx]
    refine (h.variation z hx).trans (mul_le_mul_of_nonneg_left ((bd z hx).trans ?_) (by linarith))
    exact (le_div_iff₀ p).mpr (mul_le_of_le_one_right pd u)
  have e := normal_error pm (h.regular z hx) (h.regular _ hy) (h.density z hx)
    (h.angleInv z hx) (h.angleInv _ hy) (h.derivative z hx)
    (tangent_error p h.hol h.ret bd (hz.trans_le sub)) flux
  rw [show δ*(3*M^4)/σ = 3*M^4*(δ/σ) by ring]
  simp only [moving,basis_apply,zero_smul,zero_add,one_smul,← sub_sub,torsion]
  exact e

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
