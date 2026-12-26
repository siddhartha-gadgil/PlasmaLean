/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSpectralRecovery
public import PlasmaLean.Design.CircularTraceLift

/-! # Fourier coefficients of a product with a synthesized trace -/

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

variable {s : ℕ}

/-- Multiplication by a continuous periodic function convolves the normalized
Fourier coefficients. Absolute convergence of the first series suffices. -/
theorem loadCoeff_product (hs : 4 ≤ s) (x : ScalarModes) {g : Label}
    (cg : Continuous g) (pg : Periodic g) (k : FaceMode) :
    loadCoeff (synthesis s x * g) k =
      ∑' j, loadCoeff (synthesis s x) j * loadCoeff g (k-j) := by
  obtain ⟨M,_,bd⟩ := periodic_scalar_bound cg pg.1 pg.2
  let G := fun (j : FaceMode) (q : Plane) =>
    harmonicTerm s x j q * (g q : ℂ) * conj (faceWave k q)
  have c (j) : Continuous (G j) :=
    ((continuous_const.mul (faceWave_diff j).continuous).mul (Complex.continuous_ofReal.comp cg)).mul
      (faceWave_diff k).continuous.star
  have b (j q) : ‖G j q‖ ≤ 2 * ‖x‖ * (1 / R j 0 ^ 4) * M := by
    unfold G
    rw [norm_mul,Complex.norm_conj,faceWave_norm,mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (harmonicTerm_bound hs x j q) (bd q) (abs_nonneg _) (by positivity)
  have e := faceMean_series c ((tail_summable.mul_left (2 * ‖x‖)).mul_right M) b
  simp_rw [loadCoeff_synthesis hs]
  unfold loadCoeff
  simp_rw [Pi.mul_apply,Complex.ofReal_mul,synthesis_complex,← tsum_mul_right]
  rw [e]
  apply tsum_congr
  intro j
  rw [← faceMean_mul]
  congr 1
  funext q
  have w : conj (faceWave (k-j) q) = faceWave j q * conj (faceWave k q) := by
    rw [faceWave_sub,← faceWave_neg,neg_sub]
  simp only [G,harmonicTerm,w]
  ring

end Frequency
end PlasmaLean.Circular.Construction.Flow.Persist
