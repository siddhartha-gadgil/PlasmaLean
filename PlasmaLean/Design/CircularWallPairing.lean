/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallDensityEnergy

/-! # Continuous face averages and a bulk pairing estimate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory

theorem faceMean_cont {A : ℝ → Plane → ℂ} (ca : Continuous (Function.uncurry A)) :
    Continuous (fun r => faceMean (A r)) := by
  unfold faceMean
  apply continuous_const.mul
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact ca.comp (show Continuous (fun p : (ℝ × ℝ) × ℝ => (p.1.1,p.1.2,p.2)) by fun_prop)

private theorem quad_pos {x y z : ℝ} (px : 0 ≤ x) (py : 0 ≤ y) (sq : z^2 ≤ x*y)
    (s : ℝ) : 0 ≤ x*(s*s) + z*(2*s) + y := by
  rcases px.eq_or_lt with e|p
  · subst x
    have e : z = 0 := by nlinarith
    simpa [e] using py
  apply nonneg_of_mul_nonneg_right _ p
  nlinarith [sq_nonneg (x*s+z)]

theorem bulk_pair {A B : ℝ → Plane → ℂ} {h : ℝ}
    (ca : Continuous (Function.uncurry A)) (cb : Continuous (Function.uncurry B))
    (ph : 0 ≤ h) :
    ‖∫ r in (0:ℝ)..h, faceMean (A r * B r)‖^2 ≤
      (∫ r in (0:ℝ)..h, faceCost (A r)) * (∫ r in (0:ℝ)..h, faceCost (B r)) := by
  let F := fun r => faceMean (A r * B r)
  have cf : Continuous F := faceMean_cont (A := fun r => A r * B r) (ca.mul cb)
  have cA := faceCost_continuous (F := A) ca
  have cB := faceCost_continuous (F := B) cb
  have q (s : ℝ) : 0 ≤ (∫ r in (0:ℝ)..h, faceCost (A r)) * (s*s) +
      (2 * ∫ r in (0:ℝ)..h, ‖F r‖) * s + (∫ r in (0:ℝ)..h, faceCost (B r)) := by
    have c₁ : Continuous (fun r => faceCost (A r)*(s*s)) := cA.mul (continuous_const (y := s*s))
    have c₂ : Continuous (fun r => ‖F r‖*(2*s)) := cf.norm.mul (continuous_const (y := 2*s))
    have c₃ : Continuous (fun r => faceCost (A r)*(s*s)+‖F r‖*(2*s)) := c₁.add c₂
    rw [mul_comm 2 (∫ r in (0:ℝ)..h, ‖F r‖),mul_assoc _ 2 s,
      ← intervalIntegral.integral_mul_const,← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_add (c₁.intervalIntegrable ..) (c₂.intervalIntegrable ..),
      ← intervalIntegral.integral_add (c₃.intervalIntegrable ..) (cB.intervalIntegrable ..)]
    apply intervalIntegral.integral_nonneg ph
    intro r _
    have a : Continuous (A r) := ca.comp (continuous_const.prodMk continuous_id)
    have b : Continuous (B r) := cb.comp (continuous_const.prodMk continuous_id)
    exact quad_pos (faceCost_nonneg a) (faceCost_nonneg b) (face_cauchy a b) s
  have le := discrim_le_zero q
  unfold discrim at le
  apply (pow_le_pow_left₀ (norm_nonneg _)
    (intervalIntegral.norm_integral_le_integral_norm (f := F) ph) 2).trans
  linarith

end PlasmaLean.Circular.Construction.Flow.Persist
