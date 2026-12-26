/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSpectralLoads
public import PlasmaLean.Design.CircularMovingSpectralDecay
public import PlasmaLean.Design.CircularMovingSpectralInversion

/-! # Complex Fourier loads and the real synthesis range -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open CoilControl CoilControl.SmoothBoundary
open scoped ComplexConjugate

open MeasureTheory

namespace Frequency

open scoped ContDiff

variable {s : ℕ} {h : Label}

/-- The squared weighted complex coefficients are summable at the synthesis order. -/
theorem loadCoeff_synthesis_summable (hs : 4 ≤ s) (y : ScalarModes) :
    Summable (fun k : FaceMode => (R k 0 ^ s * ‖loadCoeff (synthesis s y) k‖)^2) := by
  refine summable_of_sum_le (c := ‖y‖^2) (fun _ => sq_nonneg _) ?_
  intro S
  simpa only [loadMass,weight,Nat.add_sub_cancel,mul_pow] using loadMass_synthesis hs S y

/-- The real dual load gains the area of the angular cell and a sum of two components.
The estimate does not need continuity of the function. -/
theorem realLoad_of_complex
    (m : Summable (fun k : FaceMode => (R k 0 ^ s * ‖loadCoeff h k‖)^2)) :
    Summable (fun k : FaceMode => (R k 0 ^ s * realLoad h k)^2) := by
  apply (m.mul_left ((2*π)^4 * 2)).of_nonneg_of_le (fun _ => sq_nonneg _)
  intro k
  let z := loadCoeff h k
  have t : (z.re + z.im)^2 ≤ 2 * ‖z‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    nlinarith only [sq_nonneg (z.re - z.im)]
  change (R k 0 ^ s * ((2*π)^2 * (z.re + z.im)))^2 ≤
    (2*π)^4 * 2 * (R k 0 ^ s * ‖z‖)^2
  linear_combination ((R k 0 ^ s)^2 * (2*π)^4) * t

/-- A continuous periodic function belongs to the scalar synthesis space precisely
when its weighted complex Fourier coefficients are square summable. -/
theorem synthesis_iff_complex (hs : 4 ≤ s) (c : Continuous h) (p : Periodic h) :
    (∃ x : ScalarModes, synthesis s x = h) ↔
      Summable (fun k : FaceMode => (R k 0 ^ s * ‖loadCoeff h k‖)^2) := by
  constructor
  · rintro ⟨x,rfl⟩
    exact loadCoeff_synthesis_summable hs x
  exact fun m => synthesis_inversion hs c p (realLoad_of_complex m)

/-- At four fewer derivatives the series is absolutely summable with a uniform
lattice majorant. -/
theorem loadCoeff_abs_synthesis (s : ℕ) (x : ScalarModes) :
    Summable (fun k : FaceMode => R k 0 ^ s * ‖loadCoeff (synthesis (s+4) x) k‖) := by
  apply (tail_summable.mul_left (2 * ‖x‖)).of_nonneg_of_le
  · intro k
    exact mul_nonneg (pow_nonneg (zero_le_one.trans (one_le k 0)) _) (norm_nonneg _)
  intro k
  have pos := zero_lt_one.trans_le (one_le k 0)
  rw [loadCoeff_synthesis (by omega : 4 ≤ s+4)]
  apply (mul_le_mul_of_nonneg_left (coeff_bound (s+4) x k) (pow_nonneg pos.le s)).trans
  rw [pow_add]
  exact le_of_eq (by field_simp)

/-- Smooth real periodic functions have absolutely summable complex loads
after multiplication by any integer power of the frequency weight. -/
theorem loadCoeff_summable (s : ℕ) (c : ContDiff ℝ ∞ h) (p : Periodic h) :
    Summable (fun k : FaceMode => R k 0 ^ s * ‖loadCoeff h k‖) := by
  obtain ⟨x,rfl⟩ := synthesis_inversion (by omega : 4 ≤ s+4) c.continuous p
    (realLoad_summable _ c p)
  exact loadCoeff_abs_synthesis s x

end Frequency
end PlasmaLean.Circular.Construction.Flow.Persist
