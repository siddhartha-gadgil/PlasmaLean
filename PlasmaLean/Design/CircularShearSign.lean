/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularShearNorm

/-! # Lower bound on signed shear along the real trace -/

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

theorem Geometry.shear_signed (h : Geometry P X q Ω b M) (re : Reality P X q)
    (pb : 0 < b) (low : ∀ t : ℝ, 0 < (deriv X t).1.re)
    (pos : ∀ t : ℝ, 0 < (q (X t)).re) {c u : ℝ} (pc : 0 < c)
    (vertical : ∀ t : ℝ, c ≤ u * (jac P X t (0,1)).1.re) (t : ℝ) :
    c/M^3 ≤ u * (torsion P X q Ω t).re := by
  have pm := zero_lt_one.trans_le h.one
  have bound (t : ℝ) : (deriv X t).1.re ≤ M :=
    (Complex.re_le_norm _).trans ((norm_fst_le _).trans (h.tangent _ (by simp [pb])))
  have cast {z : ℂ} (e : z.im = 0) : (z.re : ℂ) = z := Complex.ext rfl e.symm
  have inv := h.densityInv t (by simp [pb])
  rw [norm_inv,← cast (re.density t),Complex.norm_real,Real.norm_eq_abs,abs_of_pos (pos t)] at inv
  have qt := (div_le_iff₀ (pos t)).mp (show 1/(q (X t)).re ≤ M by simpa using inv)
  rw [torsion_eq,← Complex.ofReal_add,← cast (re.density t),← cast (re.tangent t).1,
    ← cast (re.vertical t).1,← cast (re.tangent (t+Ω)).1,← Complex.ofReal_div,
    ← Complex.ofReal_mul,← Complex.ofReal_div,Complex.ofReal_re]
  rw [show u * ((q (X t)).re / (deriv X t).1.re * (jac P X t (0,1)).1.re /
      (deriv X ↑(t+Ω)).1.re) = (q (X t)).re * (u * (jac P X t (0,1)).1.re) /
      ((deriv X t).1.re * (deriv X ↑(t+Ω)).1.re) by ring]
  rw [div_le_div_iff₀ (by positivity) (mul_pos (low _) (low _))]
  calc
    _ ≤ c * (M*M) := mul_le_mul_of_nonneg_left
      (mul_le_mul (bound t) (bound (t+Ω)) (low _).le pm.le) pc.le
    _ ≤ (M*(q (X t)).re) * (u*(jac P X t (0,1)).1.re) * (M*M) := by
      have v := mul_le_mul qt (vertical t) pc.le (by linarith)
      rw [one_mul] at v
      exact mul_le_mul_of_nonneg_right v (by positivity)
    _ = _ := by ring

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
