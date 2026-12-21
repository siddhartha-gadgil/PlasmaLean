/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Tactic.Ring

/-!
# Polynomial Cauchy extension from a plane

Section 2 of the circular-island construction. Represent a three-variable
polynomial as an ordinary polynomial in z with coefficients in K[X,Y].
This gives a finite harmonic extension, with no infinite series or
truncation error. Harmonicity here is a formal polynomial identity.
-/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Harmonic
open MvPolynomial

/-- Polynomials on the initial plane. -/
abbrev Plane (K : Type*) [CommRing K] := MvPolynomial (Fin 2) K

variable {K : Type*} [Field K]

/-- The Laplace operator parallel to the plane. -/
def lap (p : Plane K) : Plane K :=
  pderiv 0 (pderiv 0 p) + pderiv 1 (pderiv 1 p)

/-- The three-dimensional Laplacian vanishes at every z coefficient. -/
def IsHarmonic (p : Polynomial (Plane K)) : Prop :=
  ∀ n, (Polynomial.derivative (Polynomial.derivative p)).coeff n + lap (p.coeff n) = 0

/-- Recurrence for the coefficients, starting from the prescribed value and normal derivative. -/
def jet (f g : Plane K) : ℕ → Plane K
  | 0 => f
  | 1 => g
  | n + 2 => C (-(((n : K) + 2) * (n + 1))⁻¹) * lap (jet f g n)

/-- A bound for the sum of the three exponents. -/
def bound (f g : Plane K) : ℕ :=
  max (f.degreeOf 0 + f.degreeOf 1) (1 + g.degreeOf 0 + g.degreeOf 1)

/-- Above the degree bound even mixed coefficients vanish. -/
theorem jet_support (f g : Plane K) (n : ℕ) (m : Fin 2 →₀ ℕ)
    (h : bound f g < n + m 0 + m 1) : (jet f g n).coeff m = 0 := by
  induction n using Nat.twoStepInduction generalizing m with
  | zero =>
    rw [jet]
    by_contra hn
    have hs := mem_support_iff.mpr hn
    have h0 := le_degreeOf_of_mem_support 0 hs
    have h1 := le_degreeOf_of_mem_support 1 hs
    unfold bound at h
    omega
  | one =>
    rw [jet]
    by_contra hn
    have hs := mem_support_iff.mpr hn
    have h0 := le_degreeOf_of_mem_support 0 hs
    have h1 := le_degreeOf_of_mem_support 1 hs
    unfold bound at h
    omega
  | more n ih _ =>
    rw [jet, coeff_C_mul, lap, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    simp only [coeff_pderiv]
    rw [ih _ (by simp; omega), ih _ (by simp; omega)]
    simp

/-- The finite three-variable polynomial given by the Cauchy data. -/
def extend (f g : Plane K) : Polynomial (Plane K) :=
  ∑ n ∈ Finset.range (bound f g + 1), Polynomial.monomial n (jet f g n)

/-- No terms are discarded by the finite cutoff. -/
theorem coeff_extend (f g : Plane K) (n : ℕ) : (extend f g).coeff n = jet f g n := by
  rw [extend, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_range]
  split
  · rfl
  · symm
    apply MvPolynomial.ext
    intro m
    simpa using jet_support f g n m (by omega)

/-- The constructed polynomial restricts to f and has normal derivative g on the plane. -/
theorem initial (f g : Plane K) :
    Polynomial.eval 0 (extend f g) = f ∧
    Polynomial.eval 0 (Polynomial.derivative (extend f g)) = g := by
  simp only [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative, coeff_extend,
    jet, Nat.cast_zero, zero_add, mul_one, and_self]

variable [CharZero K]

private theorem invert (n : ℕ) :
    (C (-(((n : K) + 2) * (n + 1))⁻¹) : Plane K) *
      ((↑(n+1 : ℕ) + 1) * ((n : Plane K) + 1)) = -1 := by
  have hn : ((n : K) + 2) * (n + 1) ≠ 0 := by
    have h : ((n+2 : ℕ) : K) * ((n+1 : ℕ) : K) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
    simpa using h
  have h := congrArg (C : K →+* Plane K) (neg_mul _ _ |>.trans
    (congrArg Neg.neg (inv_mul_cancel₀ hn)))
  simpa [Nat.cast_add, add_assoc, one_add_one_eq_two, map_ofNat] using h

/-- The polynomial extension solves the full formal Laplace equation. -/
theorem harmonic (f g : Plane K) : IsHarmonic (extend f g) := by
  intro n
  rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative, coeff_extend, coeff_extend,
    jet, mul_assoc, mul_right_comm, invert]
  simp

/-- Uniqueness with polynomial Cauchy data. -/
theorem unique (f g : Plane K) (p : Polynomial (Plane K)) (hp : IsHarmonic p)
    (hf : Polynomial.eval 0 p = f) (hg : Polynomial.eval 0 (Polynomial.derivative p) = g) :
    p = extend f g := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro n
  rw [coeff_extend]
  induction n using Nat.twoStepInduction with
  | zero => rwa [jet, Polynomial.coeff_zero_eq_eval_zero]
  | one =>
    rw [jet]
    simpa [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative] using hg
  | more n ih _ =>
    have hn := hp n
    rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative, mul_assoc, ih] at hn
    have he := congrArg
      (fun x => C (-(((n : K) + 2) * (n + 1))⁻¹) * x) hn
    change C (-(((n : K) + 2) * (n + 1))⁻¹) * (_ + _) = _ * (0 : Plane K) at he
    rw [mul_add, mul_zero, mul_left_comm, invert, mul_neg_one] at he
    rw [jet]
    exact (neg_add_eq_zero.mp he)


section Radial
open Polynomial

omit [CharZero K] in
/-- Solve a triangular jet interpolation problem. The parameter is X times v,
and multiplying the interpolant by u preserves solvability as long as both
constant terms are nonzero. -/
theorem interpolate {u v : Polynomial K} (hu : u.eval 0 ≠ 0) (hv : v.eval 0 ≠ 0)
    (f : Polynomial K) (n : ℕ) :
    ∃ p q : Polynomial K, f = u * p.comp (Polynomial.X * v) + q * Polynomial.X ^ n := by
  induction n with
  | zero => exact ⟨0, f, by simp⟩
  | succ n ih =>
    obtain ⟨p, q, hq⟩ := ih
    let a := u.eval 0 * (v.eval 0)^n
    have ha : a ≠ 0 := mul_ne_zero hu (pow_ne_zero _ hv)
    let c := q.eval 0 / a
    have he : Polynomial.X ∣ q - u * Polynomial.C c * v ^ n := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, mul_right_comm, sub_eq_zero]
      exact (mul_div_cancel₀ _ ha).symm
    obtain ⟨r, hr⟩ := he
    refine ⟨p + Polynomial.C c * Polynomial.X^n, r, ?_⟩
    rw [hq, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
      Polynomial.X_comp, mul_pow, pow_succ, sub_eq_iff_eq_add.mp hr]
    ring

/-- For any angular harmonic of order m, a polynomial in R²−1 times R^m
can realize arbitrary prescribed coefficients of X=R−1 up to order n−1. -/
theorem radial_mode (f : Polynomial K) (m n : ℕ) :
    ∃ p : Polynomial K, ∀ j < n,
      ((1 + Polynomial.X)^m * p.comp ((1 + Polynomial.X)^2 - 1)).coeff j = f.coeff j := by
  obtain ⟨p, q, h⟩ := interpolate (u := (1 + Polynomial.X)^m) (v := 2 + Polynomial.X)
    (by simp) (by simp [Polynomial.eval_ofNat]) f n
  refine ⟨p, fun j hj => ?_⟩
  rw [show (1 + Polynomial.X : Polynomial K)^2 - 1 = Polynomial.X * (2 + Polynomial.X) by ring, h,
    Polynomial.coeff_add, Polynomial.coeff_mul_X_pow', ite_eq_right (Nat.not_le.mpr hj), add_zero]

end Radial

end PlasmaLean.Circular.Harmonic
