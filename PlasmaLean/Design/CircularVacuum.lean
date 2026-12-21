/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Circular.PolynomialField
public import PlasmaLean.Design.RationalStellarator
public import PlasmaLean.Theory.Fields.CylAlgebra

/-!
# Circular-axis vacuum targets with an angular period

The toroidal part is β times the angular gradient
`(-y,x,0)/(x²+y²)` on the complement of the z-axis.
The correction is a globally defined harmonic polynomial gradient.
-/

@[expose] public section
noncomputable section

namespace PlasmaLean.Circular.PolynomialField
open Harmonic Vacuum Design.RationalStellarator

/-- A harmonic polynomial correction preserves the vacuum equations off the z-axis. -/
theorem toroidal_vacuum (β : ℝ) (p : Poly) (hp : IsHarmonic p) :
    VacuumField domain (β • toroidal + field p) := by
  have h := vacuum p hp
  have hφ := Design.RationalStellarator.toroidal_vacuum
  exact (hφ.smul β).add ⟨hφ.isOpen, h.contDiffOn.mono (Set.subset_univ _),
    fun x _ => h.div_eq_zero x trivial, fun x _ => h.curl_eq_zero x trivial⟩

/-- Arbitrary finite Fourier jets of the correction and its z-derivative
can be imposed simultaneously with any amplitude of the toroidal term. -/
theorem toroidal_fourier (β : ℝ) (s₀ s₁ : Finset ℕ) (n₀ n₁ : ℕ)
    (f₀ g₀ f₁ g₁ : ℕ → Polynomial ℝ) :
    ∃ p : Poly, VacuumField domain (β • toroidal + field p) ∧
      FourierJet.Fits s₀ n₀ f₀ g₀ (Polynomial.eval 0 p) ∧
      FourierJet.Fits s₁ n₁ f₁ g₁ (Polynomial.eval 0 (Polynomial.derivative p)) := by
  obtain ⟨p, h, hjet⟩ := FourierJet.harmonic_fourier s₀ s₁ n₀ n₁ f₀ g₀ f₁ g₁
  exact ⟨p, toroidal_vacuum β p h, hjet⟩

end PlasmaLean.Circular.PolynomialField
