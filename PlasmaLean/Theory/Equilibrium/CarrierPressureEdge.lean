/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Regular current carriers at the edge of a static scalar-pressure plasma

Quasineutral ions and electrons of bounded speed have a current bounded by
the electron number density. With positive electron pressure per particle,
the scalar MHD force law bounds the logarithmic pressure drop along a
finite path. A regular edge reaching exact vacuum must violate that bound.
-/

public section
namespace PlasmaLean.Equilibrium.CarrierPressureEdge

open Set

/-- Bound the adverse unit-direction pressure derivative when the carrier
current is bounded by K times electron density and the field by M. -/
theorem pressure_derivative {p dp n θ K M j : ℝ} (hθ : 0 < θ) (hK : 0 ≤ K)
    (hM : 0 ≤ M) (hp : n * θ ≤ p) (hj : j ≤ K * n) (hforce : -dp ≤ M * j) :
    -(M * K / θ) * p ≤ dp := by
  have h := (mul_le_mul_of_nonneg_left hj hM)
  have hbound := mul_le_mul_of_nonneg_left hp (mul_nonneg hM hK)
  have hs := mul_le_mul_of_nonneg_right (hforce.trans h) hθ.le
  have hfin : (-dp) * θ ≤ M * K * p := by linarith only [hs, hbound]
  have h' := (le_div_iff₀ hθ).mpr hfin
  linarith only [show M * K * p / θ = M * K / θ * p by ring, h']

/-- Along a finite path, Φ integrates the actual allowed logarithmic drop.
A continuous finite Φ up to the endpoint permits an integrably diverging
pointwise coefficient there. -/
theorem pressure_at_end {p dp Φ κ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hp : ContinuousOn p (Icc 0 L)) (hΦ : ContinuousOn Φ (Icc 0 L))
    (hd : ∀ s ∈ Ioo 0 L, HasDerivAt p (dp s) s)
    (hk : ∀ s ∈ Ioo 0 L, HasDerivAt Φ (κ s) s)
    (force : ∀ s ∈ Ioo 0 L, -(κ s) * p s ≤ dp s) :
    Real.exp (Φ 0) * p 0 ≤ Real.exp (Φ L) * p L := by
  let f := fun s => Real.exp (Φ s) * p s
  have hder (s : ℝ) (hs : s ∈ Ioo 0 L) :
      HasDerivAt f (Real.exp (Φ s) * κ s * p s + Real.exp (Φ s) * dp s) s := by
    exact ((hk s hs).exp.mul (hd s hs))
  obtain ⟨s, hs, heq⟩ := exists_deriv_eq_slope f hL
    ((Real.continuous_exp.comp_continuousOn hΦ).mul hp)
    (fun x hx => (hder x hx).differentiableAt.differentiableWithinAt)
  rw [(hder s hs).deriv, sub_zero] at heq
  have hh := mul_le_mul_of_nonneg_left (force s hs) (Real.exp_pos (Φ s)).le
  have hsign : 0 ≤ (f L - f 0) / L := by linarith only [heq, hh]
  have h := (le_div_iff₀ hL).mp hsign
  simpa only [zero_mul, sub_nonneg] using h

/-- A hot starting point contradicts an exact vacuum endpoint under the
finite logarithmic drop estimate. -/
theorem no_vacuum_endpoint {start finish p q : ℝ} (hp : 0 < p) (hq : q = 0)
    (drop : Real.exp start * p ≤ Real.exp finish * q) : False := by
  rw [hq, mul_zero] at drop
  exact (mul_pos (Real.exp_pos _) hp).not_ge drop

end PlasmaLean.Equilibrium.CarrierPressureEdge
