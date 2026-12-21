/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Circular.Harmonic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Real Cartesian realization of finite Fourier jets about a circle

Pull planar polynomials back along the ray with angular parameter t and
formal radial increment X = R − 1. Fit a prescribed finite Fourier sum
at each order, for both the trace and normal derivative of one harmonic
polynomial. The coefficients prescribe Taylor coefficients, without factorials.
-/

@[expose] public section
noncomputable section

namespace PlasmaLean.Circular.FourierJet
open Harmonic Polynomial Real

/-- Pullback along the radial line at angle t. -/
def ray (t : ℝ) : Plane ℝ →+* Polynomial ℝ :=
  MvPolynomial.eval₂Hom C (fun i =>
    C (if i = 0 then cos t else sin t) * (1 + X))

/-- Cartesian real and imaginary parts of the mth power of x+iy. -/
def basis : ℕ → Plane ℝ × Plane ℝ
  | 0 => (1, 0)
  | m + 1 =>
    let p := basis m
    (p.1 * MvPolynomial.X 0 - p.2 * MvPolynomial.X 1,
     p.2 * MvPolynomial.X 0 + p.1 * MvPolynomial.X 1)

/-- The two basis polynomials produce pure harmonics with common radial power. -/
theorem ray_basis (t : ℝ) (m : ℕ) :
    ray t (basis m).1 = C (cos (m*t)) * (1 + X)^m ∧
    ray t (basis m).2 = C (sin (m*t)) * (1 + X)^m := by
  induction m with
  | zero => simp [basis]
  | succ m ih =>
    have h0 : ray t (MvPolynomial.X 0) = C (cos t) * (1+X) := by
      simp [ray, MvPolynomial.eval₂Hom_X']
    have h1 : ray t (MvPolynomial.X 1) = C (sin t) * (1+X) := by
      simp [ray, MvPolynomial.eval₂Hom_X']
    simp only [basis, map_add, map_sub, map_mul, h0, h1, ih.1, ih.2,
      Nat.cast_succ, add_mul, one_mul, cos_add, sin_add, pow_succ]
    constructor <;> ring

/-- Squared radius minus one in the initial plane. -/
def shift : Plane ℝ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1

/-- Substitution of the radial factor into the Cartesian polynomial. -/
theorem ray_shift (t : ℝ) :
    ray t shift = (1 + X)^2 - 1 := by
  simp only [shift, ray, map_sub, map_add, map_pow, map_one, MvPolynomial.eval₂Hom_X']
  simp [mul_pow, ← add_mul, ← map_pow, ← map_add,
    cos_sq_add_sin_sq]

/-- Evaluate the univariate radial factor in the plane, then restrict to a ray. -/
theorem ray_subst (t : ℝ) (p : Polynomial ℝ) :
    ray t (eval₂ MvPolynomial.C shift p) = p.comp ((1+X)^2-1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, map_add, hp, hq, add_comp]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, map_mul,
      map_pow, ray_shift, mul_comp, C_comp, pow_comp, X_comp]
    rw [ray, MvPolynomial.eval₂Hom_C]

/-- Fourier data for each desired radial Taylor coefficient, below order n. -/
def Fits (s : Finset ℕ) (n : ℕ) (f g : ℕ → Polynomial ℝ) (p : Plane ℝ) : Prop :=
  ∀ (t : ℝ) (j : ℕ), j < n → (ray t p).coeff j =
    ∑ m ∈ s, (cos (m*t) * (f m).coeff j + sin (m*t) * (g m).coeff j)

/-- Solve all the radial interpolation problems at once with one planar polynomial. -/
theorem planar (s : Finset ℕ) (n : ℕ) (f g : ℕ → Polynomial ℝ) :
    ∃ p : Plane ℝ, Fits s n f g p := by
  choose u hu using (fun m => radial_mode (f m) m n)
  choose v hv using (fun m => radial_mode (g m) m n)
  refine ⟨∑ m ∈ s, ((basis m).1 * eval₂ MvPolynomial.C shift (u m) +
    (basis m).2 * eval₂ MvPolynomial.C shift (v m)), ?_⟩
  intro t j hj
  rw [map_sum, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro m _
  rw [map_add, map_mul, map_mul, (ray_basis t m).1, (ray_basis t m).2, ray_subst,
    ray_subst, mul_assoc, mul_assoc (C (sin (m * t))), Polynomial.coeff_add, coeff_C_mul,
    coeff_C_mul, hu m j hj, hv m j hj]

/-- Simultaneously prescribe the trace and first z-derivative jets about the unit
circle by a single three-variable harmonic polynomial. The two mode sets and
radial orders may differ. -/
theorem harmonic_fourier (s₀ s₁ : Finset ℕ) (n₀ n₁ : ℕ) (f₀ g₀ f₁ g₁ : ℕ → Polynomial ℝ) :
    ∃ p : Polynomial (Plane ℝ), IsHarmonic p ∧
      Fits s₀ n₀ f₀ g₀ (Polynomial.eval 0 p) ∧
      Fits s₁ n₁ f₁ g₁ (Polynomial.eval 0 (derivative p)) := by
  obtain ⟨u, hu⟩ := planar s₀ n₀ f₀ g₀
  obtain ⟨v, hv⟩ := planar s₁ n₁ f₁ g₁
  refine ⟨Harmonic.extend u v, harmonic u v, ?_⟩
  rw [(initial u v).1, (initial u v).2]
  exact ⟨hu, hv⟩

end PlasmaLean.Circular.FourierJet
