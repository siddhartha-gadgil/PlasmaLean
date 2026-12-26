/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Angular degree one at the shaped conducting wall

The highest two cell frequencies in the wall tangency equation exclude its
continuous conformal motions. The geometric and kinetic reductions are in N-339.
-/

public section

noncomputable section

namespace PlasmaLean.Design.ConformalWallCurrent

open Polynomial

/-- On a sphere, restriction of a homogeneous quadratic form to a constant
forces equal diagonal terms and vanishing mixed terms. The hypotheses here
are the three axis and three bisector evaluations after rescaling. -/
theorem sphere_quadrupole {a b c d e f k : ℝ}
    (x : a = k) (y : b = k) (z : c = k) (xy : a + b + 2 * d = 2 * k)
    (xz : a + c + 2 * e = 2 * k) (yz : b + c + 2 * f = 2 * k) :
    a = b ∧ b = c ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The homogeneous special conformal term has squared norm |c|² |y|⁴.
This identity gives uniqueness once the value and first derivative vanish. -/
theorem special_conformal_norm (a b c x y z : ℝ) :
    (2 * (a * x + b * y + c * z) * x - (x ^ 2 + y ^ 2 + z ^ 2) * a) ^ 2 +
    (2 * (a * x + b * y + c * z) * y - (x ^ 2 + y ^ 2 + z ^ 2) * b) ^ 2 +
    (2 * (a * x + b * y + c * z) * z - (x ^ 2 + y ^ 2 + z ^ 2) * c) ^ 2 =
    (a ^ 2 + b ^ 2 + c ^ 2) * (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 := by ring

/-- Eliminate the special conformal coefficient using frequency 156 of the
original Laurent polynomial, equivalently coefficient 312 after clearing. -/
theorem highest_cubic {P rest : ℂ[X]} {c : ℂ} (degree : P.natDegree ≤ 104)
    (top : P.coeff 104 ≠ 0) (low : rest.natDegree < 312)
    (equation : C c * P ^ 3 + rest = 0) : c = 0 := by
  have two := coeff_mul_add_eq_of_natDegree_le degree degree
  have d₂ : (P * P).natDegree ≤ 208 := natDegree_mul_le.trans (Nat.add_le_add degree degree)
  have three := coeff_mul_add_eq_of_natDegree_le d₂ degree
  have h := congrArg (fun q : ℂ[X] => q.coeff 312) equation
  change (C c * P ^ 3 + rest).coeff 312 = (0 : ℂ[X]).coeff 312 at h
  rw [coeff_add, coeff_C_mul, coeff_eq_zero_of_natDegree_lt low, coeff_zero,
    add_zero, show P ^ 3 = P * P * P by ring, three, two] at h
  exact (mul_eq_zero.mp h).resolve_right (mul_ne_zero (mul_ne_zero top top) top)

/-- Once the cubic term vanishes, the next highest frequency detects a
real dilation and an imaginary multiple of the angular velocity separately. -/
theorem next_frequency {P U rest : ℂ[X]} {scale turn : ℝ}
    (pBound : P.natDegree ≤ 104) (uBound : U.natDegree ≤ 104) (top : P.coeff 104 ≠ 0)
    (deriv : U.coeff 104 = 52 * Complex.I * P.coeff 104) (low : rest.natDegree < 208)
    (equation : C (scale : ℂ) * (P * P) - C (turn : ℂ) * (P * U) + rest = 0) :
    scale = 0 ∧ turn = 0 := by
  have h := congrArg (fun q : ℂ[X] => q.coeff 208) equation
  change (_ + rest).coeff 208 = (0 : ℂ[X]).coeff 208 at h
  rw [coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_eq_zero_of_natDegree_lt low,
    coeff_zero, add_zero, coeff_mul_add_eq_of_natDegree_le pBound pBound,
    coeff_mul_add_eq_of_natDegree_le pBound uBound, deriv] at h
  have factor : ((scale : ℂ) - 52 * (turn : ℂ) * Complex.I) *
      (P.coeff 104 * P.coeff 104) = 0 := by linear_combination h
  have h₀ := (mul_eq_zero.mp factor).resolve_right (mul_ne_zero top top)
  have realPart := congrArg Complex.re h₀
  have imagPart := congrArg Complex.im h₀
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.I_re, Complex.mul_im, zero_mul, add_zero,
    Complex.I_im, mul_one, sub_self, Complex.zero_re, Complex.sub_im, zero_sub, Complex.zero_im,
    neg_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at realPart imagPart
  exact ⟨realPart, imagPart⟩

/-- The complete cleared tangency equation at the top of the meridian.
Here `turn` is the cell count times the physical angular velocity. -/
theorem wall_tangency {P Q U : ℂ[X]} {c scale turn a cells : ℝ}
    (hp : P.natDegree ≤ 104) (hq : Q.natDegree ≤ 104) (hu : U.natDegree ≤ 104)
    (top : P.coeff 104 ≠ 0) (deriv : U.coeff 104 = 52 * Complex.I * P.coeff 104)
    (eqn : C (c : ℂ) * P ^ 3 + X ^ 52 *
      (C (scale : ℂ) * (P * P) + C ((2 * c * cells : ℝ) : ℂ) * (P * Q) -
       C (turn : ℂ) * (P * U) + X ^ 52 *
       (C ((a - c * cells ^ 2 : ℝ) : ℂ) * P + C ((scale * cells : ℝ) : ℂ) * Q)) = 0) :
    c = 0 ∧ scale = 0 ∧ turn = 0 ∧ a = 0 := by
  have timesConst {F : ℂ[X]} {n : ℕ} (z : ℂ) (hf : F.natDegree ≤ n) :
      (C z * F).natDegree ≤ n := natDegree_mul_le.trans (by simpa using hf)
  have product {F G : ℂ[X]} (hf : F.natDegree ≤ 104) (hg : G.natDegree ≤ 104) :
      (F * G).natDegree ≤ 208 := natDegree_mul_le.trans (Nat.add_le_add hf hg)
  have shift {F : ℂ[X]} {n : ℕ} (hf : F.natDegree ≤ n) :
      (X ^ 52 * F).natDegree ≤ 52 + n := natDegree_mul_le.trans
    (Nat.add_le_add (natDegree_X_pow_le _) hf)
  have lower (x y : ℂ) : (X ^ 52 * (C x * P + C y * Q)).natDegree ≤ 156 :=
    shift ((natDegree_add_le _ _).trans (max_le (timesConst x hp) (timesConst y hq)))
  have hc : (c : ℂ) = 0 := by
    apply highest_cubic hp top _ eqn
    apply lt_of_le_of_lt (shift (n := 208) _) (by decide)
    apply (natDegree_add_le _ _).trans (max_le _ ((lower _ _).trans (by decide)))
    apply (natDegree_sub_le _ _).trans (max_le _ (timesConst _ (product hp hu)))
    exact (natDegree_add_le _ _).trans (max_le (timesConst _ (product hp hp))
      (timesConst _ (product hp hq)))
  have cz : c = 0 := by exact_mod_cast hc
  subst c
  have nonzero : (X ^ 52 : ℂ[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
  simp only [Complex.ofReal_zero, map_zero, zero_mul, zero_add, mul_zero, add_zero, sub_zero]
    at eqn
  have quadratic := (mul_eq_zero.mp eqn).resolve_left nonzero
  obtain ⟨sz, tz⟩ := next_frequency hp hu top deriv ((lower _ _).trans_lt (by decide)) quadratic
  subst scale
  subst turn
  simp only [Complex.ofReal_zero, map_zero, zero_mul, sub_zero, zero_add, add_zero] at quadratic
  have last := (mul_eq_zero.mp quadratic).resolve_left nonzero
  have pne : P ≠ 0 := by
    intro zero
    exact top (by simp [zero])
  have ca := (mul_eq_zero.mp last).resolve_right pne
  have az : a = 0 := by exact_mod_cast (C_eq_zero.mp ca)
  exact ⟨rfl, rfl, rfl, az⟩


/-- The surviving constant vertical translation fails tangency on the
positive graph. -/
theorem vertical_translation {a radius : ℝ} (positive : 0 < radius)
    (tangent : a * radius = 0) : a = 0 :=
  (mul_eq_zero.mp tangent).resolve_right positive.ne'

/-- Relativistic kinetic energy bounds the speed on all trapped shells.
Here the measured energy bound is in joules. -/
theorem trapped_speed {mass kinetic speed voltage charge : ℝ} (pos : 0 < mass)
    (energy : mass * speed ^ 2 / 2 ≤ kinetic) (trapped : kinetic ≤ charge * voltage) :
    speed ^ 2 ≤ 2 * charge * voltage / mass := by
  apply (le_div_iff₀ pos).mpr
  linarith

/-- A one-volt potential range and the stated density bounds cannot carry
eight megaamperes across a 0.34 square-metre cut using only trapped dipoles. -/
theorem one_volt_current {area density current : ℝ}
    (areaPos : 0 ≤ area) (areaCap : area ≤ 0.34)
    (densityCap : density ≤ 1.603e-19 * 1e20 * (6e5 + 1e4))
    (currentCap : current ≤ area * density) : current < 8e6 := by
  have upper := mul_le_mul_of_nonneg_left densityCap areaPos
  linarith

end PlasmaLean.Design.ConformalWallCurrent
