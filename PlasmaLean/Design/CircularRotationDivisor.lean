/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularExactGerm

/-! # Signed Fourier divisors for the selected rotation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open CircleEquation Real
open scoped ComplexConjugate

def divisor (Ω : ℝ) (k : ℤ) := Complex.exp (Complex.I * (k:ℂ) * Ω) - 1

theorem divisor_conj (Ω : ℝ) (k : ℤ) : conj (divisor Ω k) = divisor Ω (-k) := by
  simp [divisor, ← Complex.exp_conj]

theorem lower {τ s r : ℝ} (hf : GoodFrequency τ s r) (k : ℤ) (hk : k ≠ 0) :
    s^2 * (|τ|/(4*π)) ≤ |(k:ℝ)| * ‖divisor (shift τ s r) k‖ := by
  have h := hf.2 k.natAbs (Int.natAbs_pos.mpr hk)
  have eq : (((k.natAbs:ℝ) * shift τ s r : ℝ) : ℂ) * Complex.I =
      Complex.I * (|k|:ℤ) * shift τ s r := by
    rw [Complex.ofReal_mul,Complex.ofReal_natCast,← Int.natCast_natAbs,Int.cast_natCast]
    ring
  change _ ≤ (k.natAbs:ℝ) * ‖Complex.exp ((((k.natAbs:ℝ) * shift τ s r : ℝ) : ℂ) * Complex.I) - 1‖ at h
  rw [eq,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs] at h
  change _ ≤ _ * ‖divisor (shift τ s r) |k|‖ at h
  rcases le_total 0 k with hp|hn
  · rwa [abs_of_nonneg hp] at h
  · rwa [abs_of_nonpos hn,← divisor_conj,Complex.norm_conj] at h

end PlasmaLean.Circular.Construction.Flow.RotationSeries
