/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Circular.FourierJet
public import PlasmaLean.Kernel.Vacuum
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Cartesian polynomial potentials and their vacuum fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.PolynomialField
open Harmonic Vacuum Polynomial

/-- Real polynomial in Cartesian coordinates, keeping z separate. -/
abbrev Poly := Polynomial (Plane ℝ)

/-- Formal derivative in a coordinate of the initial plane. -/
def horizontal (i : Fin 2) (p : Poly) : Poly :=
  AddMonoidAlgebra.ofCoeff (p.coeff.mapRange (MvPolynomial.pderiv i) (map_zero _))

/-- Coefficient description of horizontal differentiation. -/
theorem hori (i : Fin 2) (p : Poly) (n : ℕ) :
    (horizontal i p).coeff n = MvPolynomial.pderiv i (p.coeff n) := by
  rw [horizontal, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.mapRange_apply]

/-- Formal spatial partial derivative. -/
def D (i : Fin 3) (p : Poly) : Poly :=
  Fin.lastCases (derivative p) (fun j => horizontal j p) i

/-- The two horizontal components. -/
theorem Dxy (i : Fin 2) (p : Poly) : D i.castSucc p = horizontal i p := by simp [D]

/-- The vertical component. -/
theorem Dz (p : Poly) : D (Fin.last 2) p = derivative p := by rw [D, Fin.lastCases_last]

/-- Evaluate the potential in Euclidean three-space. -/
def value (p : Poly) (x : Euclid3) : ℝ :=
  eval₂ (MvPolynomial.eval fun j => x j.castSucc) (x (Fin.last 2)) p

private def Good (p : Poly) : Prop :=
  ContDiff ℝ 2 (value p) ∧ ∀ x i, fderiv ℝ (value p) x (coordVec i) = value (D i p) x

private theorem Dadd (p q : Poly) (i : Fin 3) : D i (p+q) = D i p + D i q := by
  induction i using Fin.lastCases with
  | last => rw [Dz, Dz, Dz, map_add]
  | cast j =>
    rw [Dxy, Dxy, Dxy]
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro n
    simp only [hori, Polynomial.coeff_add, map_add]

private theorem Good.add {p q : Poly} (hp : Good p) (hq : Good q) : Good (p+q) := by
  have e (a b : Poly) : value (a+b) = fun x => value a x + value b x := by
    funext x; simp [value, eval₂_add]
  refine ⟨by rw [e]; exact hp.1.add hq.1, ?_⟩
  intro x i
  rw [Dadd, e, e, fderiv_fun_add (hp.1.differentiable (by simp) x)
    (hq.1.differentiable (by simp) x), add_apply, hp.2, hq.2]

private theorem Good.times {p q : Poly} (hp : Good p) (j : Fin 3)
    (he : ∀ x, value q x = value p x * x j)
    (hd : ∀ x i, value (D i q) x = value (D i p) x * x j + value p x * (coordVec i) j) :
    Good q := by
  let pr : Euclid3 →L[ℝ] ℝ := EuclideanSpace.proj j
  have eq : value q = fun x => value p x * pr x := funext he
  refine ⟨by rw [eq]; exact hp.1.mul pr.contDiff, ?_⟩
  intro x i
  rw [eq, hd, fderiv_fun_mul (hp.1.differentiable (by simp) x) (pr.differentiable x),
    pr.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, hp.2]
  change value p x * (coordVec i) j + x j * _ = _
  ring

private theorem Dbase (p : Plane ℝ) (i : Fin 2) :
    D i.castSucc (C p) = C (MvPolynomial.pderiv i p) := by
  rw [Dxy]
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro n
  rw [hori, coeff_C, coeff_C]
  split <;> simp

private theorem good_base (p : Plane ℝ) : Good (C p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have he : value (C (MvPolynomial.C a)) = fun _ => a := by
      funext x; simp [value, eval₂_C]
    refine ⟨by rw [he]; exact contDiff_const, ?_⟩
    intro x i
    rw [he, fderiv_const_apply]
    induction i using Fin.lastCases with
    | last => rw [Dz]; simp [value]
    | cast j => rw [Dbase]; simp [value]
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p j hp =>
    apply hp.times j.castSucc
    · intro x
      simp [value, eval₂_C]
    intro x i
    induction i using Fin.lastCases with
    | last =>
      rw [Dz, Dz]
      simp [value, coordVec, PiLp.single_apply]
      exact fun e => False.elim (Fin.castSucc_ne_last j e)
    | cast k =>
      rw [Dbase, Dbase]
      simp [value, eval₂_C, MvPolynomial.pderiv_X,
        coordVec, PiLp.single_apply, Pi.single_apply]
      split <;> simp [add_comm, mul_comm]

private theorem good (p : Poly) : Good p := by
  induction p using Polynomial.induction_on with
  | C a => exact good_base a
  | add p q hp hq => exact hp.add hq
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc]
    apply ih.times (Fin.last 2)
    · intro x; simp [value, eval₂_mul]
    intro x i
    induction i using Fin.lastCases with
    | last =>
      rw [Dz, Dz, derivative_mul]
      simp [value, eval₂_add, eval₂_mul, coordVec]
    | cast j =>
      rw [Dxy, Dxy]
      have h (r : Poly) : horizontal j (r * X) = horizontal j r * X := by
        apply AddMonoidAlgebra.ext
        apply Finsupp.ext
        intro k
        cases k with
        | zero => rw [hori, coeff_mul_X_zero, coeff_mul_X_zero, map_zero]
        | succ k => rw [hori, coeff_mul_X, coeff_mul_X, hori]
      rw [h]
      simp [value, eval₂_mul, coordVec, PiLp.single_apply]
      exact fun e => False.elim (Fin.castSucc_ne_last j e.symm)

/-- The field of the potential, evaluated in Cartesian components. -/
def field (p : Poly) (x : Euclid3) : Euclid3 :=
  WithLp.toLp 2 (fun i => value (D i p) x)

/-- The components really are the spatial derivatives of the potential. -/
theorem gradient (p : Poly) (x : Euclid3) (i : Fin 3) :
    fderiv ℝ (value p) x (coordVec i) = field p x i := (good p).2 x i

/-- Regularity of the induced field. -/
theorem smooth (p : Poly) : ContDiff ℝ 2 (field p) :=
  (contDiff_piLp 2).mpr fun i => (good (D i p)).1

/-- Component identity for the actual field derivative. -/
theorem jac (p : Poly) (x : Euclid3) (i j : Fin 3) :
    fderiv ℝ (field p) x (coordVec i) j = value (D i (D j p)) x := by
  let pr : Euclid3 →L[ℝ] ℝ := EuclideanSpace.proj j
  have h := pr.hasFDerivAt.comp x (((smooth p).differentiable (by simp) x).hasFDerivAt)
  have he := (good (D j p)).2 x i
  change fderiv ℝ (pr ∘ field p) x (coordVec i) = _ at he
  rw [h.fderiv] at he
  exact he

private theorem mixed (i : Fin 2) (p : Poly) :
    horizontal i (derivative p) = derivative (horizontal i p) := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro n
  rw [hori, coeff_derivative, coeff_derivative, hori]
  simp [mul_comm]

/-- Commutation of formal mixed partial derivatives. -/
theorem commute (i j : Fin 3) (p : Poly) : D i (D j p) = D j (D i p) := by
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · rfl
  · rw [Dz, Dxy, Dxy, Dz, mixed]
  · rw [Dz, Dxy, Dxy, Dz, mixed]
  · rw [Dxy, Dxy, Dxy, Dxy]
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro n
    rw [hori, hori, hori, hori, MvPolynomial.pderiv_comm]

/-- A harmonic polynomial supplies a vacuum magnetic field on all of space. -/
theorem vacuum (p : Poly) (hp : IsHarmonic p) : VacuumField Set.univ (field p) := by
  refine ⟨isOpen_univ, (smooth p).contDiffOn, fun x _ => ?_, fun x _ => ?_⟩
  · rw [fieldDiv, divOp_apply, jac, jac, jac]
    have he : D 0 (D 0 p) + D 1 (D 1 p) + D 2 (D 2 p) = 0 := by
      change horizontal 0 (horizontal 0 p) + horizontal 1 (horizontal 1 p) +
        derivative (derivative p) = 0
      apply AddMonoidAlgebra.ext
      apply Finsupp.ext
      intro n
      rw [coeff_add, coeff_add, hori, hori, hori, hori, coeff_zero, add_comm]
      exact hp n
    have hv := congrArg (fun r => value r x) he
    simpa [value, eval₂_add] using hv
  · rw [fieldCurl, curlOp_eq_zero_iff]
    intro i j
    rw [jac, jac, commute]

/-- Prescribe the Fourier jets of the planar value and normal derivative
and obtain a C² vacuum field from a harmonic potential with those jets. -/
theorem vacuum_fourier (s₀ s₁ : Finset ℕ) (n₀ n₁ : ℕ) (f₀ g₀ f₁ g₁ : ℕ → Polynomial ℝ) :
    ∃ p : Poly, VacuumField Set.univ (field p) ∧
      FourierJet.Fits s₀ n₀ f₀ g₀ (Polynomial.eval 0 p) ∧
      FourierJet.Fits s₁ n₁ f₁ g₁ (Polynomial.eval 0 (derivative p)) := by
  obtain ⟨p, h, hjet⟩ := FourierJet.harmonic_fourier s₀ s₁ n₀ n₁ f₀ g₀ f₁ g₁
  exact ⟨p, vacuum p h, hjet⟩

/-- The Cartesian polynomial potential is twice continuously differentiable. -/
theorem potential_smooth (p : Poly) : ContDiff ℝ 2 (value p) := (good p).1

end PlasmaLean.Circular.PolynomialField
