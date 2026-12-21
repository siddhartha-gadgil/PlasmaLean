/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularIterationPrepared

/-! # Bounds for the moving shear in terms of geometric data -/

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

theorem torsion_eq (P : Angles → Angles) (X : ℂ → Angles) (q : Angles → ℂ) (Ω : ℝ) (z : ℂ) :
    torsion P X q Ω z =
    q (X z) / (deriv X z).1 * (jac P X z (0,1)).1 / (deriv X (z+Ω)).1 := by
  unfold torsion
  rw [show transverse (deriv X z) (q (X z)) =
      (q (X z) / (deriv X z).1) • ((0,1) : Angles) by simp [transverse],map_smul]
  rfl

theorem Geometry.shear_bound (h : Geometry P X q Ω b M) {z : ℂ} (hz : |z.im| < b) :
    ‖torsion P X q Ω z‖ ≤ M^4 := by
  have hy : |(z+(Ω:ℂ)).im| < b := by simpa using hz
  have pm := zero_lt_one.trans_le h.one
  have bd := transverse_bound (h.density z hz) (h.angleInv z hz)
  unfold torsion
  rw [div_eq_mul_inv,norm_mul]
  have n := (norm_fst_le _).trans ((jac P X z).le_opNorm (transverse (deriv X z) (q (X z))))
  refine (mul_le_mul (n.trans (mul_le_mul (h.derivative z hz) bd (norm_nonneg _) pm.le))
    (h.angleInv _ hy) (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
