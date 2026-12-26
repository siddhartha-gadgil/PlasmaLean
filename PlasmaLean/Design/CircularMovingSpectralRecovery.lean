/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSpectralTrials

/-! # Recovery and faithfulness for the infinite synthesized traces -/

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

/-- Opposite signed modes make the complex sum real at every point. -/
theorem synthesis_complex (s : ℕ) (x : ScalarModes) (q : Plane) :
    (synthesis s x q : ℂ) = ∑' k, harmonicTerm s x k q := by
  have e : conj (∑' k, harmonicTerm s x k q) = ∑' k, harmonicTerm s x k q := by
    rw [Complex.conj_tsum]
    simpa only [Equiv.neg_apply,harmonicTerm,realCoeff_neg,faceWave_neg,map_mul] using
      (Equiv.neg FaceMode).tsum_eq (fun k => harmonicTerm s x k q)
  have i := congrArg Complex.im e
  rw [Complex.conj_im] at i
  apply Complex.ext
  · rfl
  rw [Complex.ofReal_im]
  linarith

private theorem faceMean_cell {F : Plane → ℂ} (c : Continuous F) :
    faceMean F = ((2*(π:ℂ))⁻¹)^2 * ∫ q, F q ∂cellMeasure := by
  have h : Integrable F cellMeasure := by
    rw [cellMeasure,Measure.prod_restrict]
    exact (c.continuousOn.integrableOn_compact (μ := volume.prod volume)
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  simp only [faceMean,intervalIntegral.integral_of_le two_pi_pos.le]
  congr 1
  exact (integral_prod _ h).symm

/-- The uniform lattice majorant permits summing inside the normalized face integral. -/
theorem faceMean_series {G : FaceMode → Plane → ℂ} {A : FaceMode → ℝ}
    (cg : ∀ k, Continuous (G k)) (sa : Summable A) (bd : ∀ k q, ‖G k q‖ ≤ A k) :
    faceMean (fun q => ∑' k, G k q) = ∑' k, faceMean (G k) := by
  have e := hasSum_integral_of_dominated_convergence (μ := cellMeasure)
    (F := G) (f := fun q => ∑' k, G k q) (fun k _ => A k)
    (fun k => (cg k).aestronglyMeasurable) (fun k => Filter.Eventually.of_forall (bd k))
    (Filter.Eventually.of_forall (fun _ => sa)) (integrable_const _)
    (Filter.Eventually.of_forall (fun q => (sa.of_norm_bounded (fun k => bd k q)).hasSum))
  rw [faceMean_cell (continuous_tsum cg sa bd),← e.tsum_eq,← tsum_mul_left]
  exact tsum_congr (fun k => (faceMean_cell (cg k)).symm)

/-- Extracting any normalized Fourier coefficient recovers its complex amplitude. -/
theorem loadCoeff_synthesis (hs : 4 ≤ s) (x : ScalarModes) (k : FaceMode) :
    loadCoeff (synthesis s x) k = realCoeff (amplitude s x) k := by
  let G := fun (j : FaceMode) (q : Plane) => harmonicTerm s x j q * conj (faceWave k q)
  have c (j) : Continuous (G j) :=
    (continuous_const.mul (faceWave_diff j).continuous).mul (faceWave_diff k).continuous.star
  have b (j q) : ‖G j q‖ ≤ 2 * ‖x‖ * (1 / R j 0 ^ 4) := by
    unfold G
    rw [norm_mul,Complex.norm_conj,faceWave_norm,mul_one]
    exact harmonicTerm_bound hs x j q
  have e := faceMean_series c (tail_summable.mul_left (2 * ‖x‖)) b
  have f (j) : faceMean (G j) = if j = k then realCoeff (amplitude s x) j else 0 := by
    simp only [G,harmonicTerm,mul_assoc,faceMean_mul,face_orthogonal]
    split <;> simp
  unfold loadCoeff
  simp_rw [synthesis_complex,← tsum_mul_right]
  rw [e]
  simp_rw [f]
  simp

/-- The real dual coordinate includes the area of the angular cell. -/
theorem realLoad_synthesis (hs : 4 ≤ s) (x : ScalarModes) (k : FaceMode) :
    realLoad (synthesis s x) k = (2*π)^2 * amplitude s x k := by
  simp only [realLoad,loadCoeff_synthesis hs,realCoeff_apply]
  ring

/-- The synthesized trace determines the normalized sequence uniquely. -/
theorem synthesis_injective (hs : 4 ≤ s) : Function.Injective (synthesis s) := by
  intro x y eq
  apply lp.ext
  funext k
  have h := congrArg (fun f => realLoad f k) eq
  simp only [realLoad_synthesis hs] at h
  have p := pow_pos (zero_lt_one.trans_le (one_le k 0)) s
  exact (div_left_inj₀ p.ne').mp (mul_left_cancel₀ (sq_pos_of_pos two_pi_pos).ne' h)

/-- Both surface heights together separate the two-face Hilbert coordinates. -/
theorem height_injective (hs : 4 ≤ s) : Function.Injective (fun x b => height s b x) := by
  intro x y eq
  apply lp.ext
  funext j
  exact congrArg (fun z : ScalarModes => z j.2) (synthesis_injective hs (congrFun eq j.1))

/-- Read the physical coefficient of either face by angular integration. -/
theorem realLoad_height (hs : 4 ≤ s) (x : Spectral) (b : Bool) (k : FaceMode) :
    realLoad (height s b x) k = (2*π)^2 * physical s x b k :=
  realLoad_synthesis hs (component b x) k

/-- Angular recovery agrees with finite restriction on arbitrary infinite traces. -/
theorem recover_height (hs : 4 ≤ s) (S : Finset FaceMode) (x : Spectral) :
    recover S (height s false x) (height s true x) = readModes s S x := by
  funext j
  rcases j with ⟨b,k⟩
  cases b <;> simp [recover,readModes,realLoad_height hs]

end Frequency
end PlasmaLean.Circular.Construction.Flow.Persist
