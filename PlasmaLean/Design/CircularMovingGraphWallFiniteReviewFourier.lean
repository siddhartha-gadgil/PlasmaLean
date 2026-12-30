/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteReducedFourth
public import PlasmaLean.Design.CircularMovingGraphWallFiniteLiftDerivative

/-! # Fourth Fourier moments give four continuous derivatives and a first-order bound -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Audit
open FiniteLift WallVacuum

/-- Continuous periodic height with a finite absolute fourth Fourier moment. -/
structure Fourth (f : Label) : Prop where
  continuous : Continuous f
  periodic : Periodic f
  high : Summable (fun k => Frequency.R k 0 ^ 4 * ‖loadCoeff f k‖)

variable {f : Label} {m n : ℕ}

theorem fourth_of_regular (u : FiniteLift.Regular f) : Fourth f :=
  ⟨u.continuous,u.periodic,u.summable (by norm_num)⟩

theorem Fourth.summable (u : Fourth f) (h : n ≤ 4) :
    Summable (fun k => Frequency.R k 0 ^ n * ‖loadCoeff f k‖) :=
  u.high.of_nonneg_of_le (summand_nonneg n f) (summand_le h f)

theorem Fourth.mono (u : Fourth f) (l : m ≤ n) (h : n ≤ 4) :
    size m f ≤ size n f :=
  (u.summable (l.trans h)).tsum_le_tsum (summand_le l f) (u.summable h)

theorem Fourth.coeff (u : Fourth f) (h : n ≤ 4) (k : FaceMode) :
    Frequency.R k 0 ^ n * ‖loadCoeff f k‖ ≤ size n f :=
  (u.summable h).le_tsum k (fun _ _ => summand_nonneg ..)

/-- Synthesis with four derivatives of weight suffices for Fourier inversion. -/
theorem Fourth.represent (u : Fourth f) :
    ∃ x : ScalarModes, synthesis 4 x = f := by
  apply (synthesis_iff_complex (by norm_num : 4 ≤ 4) u.continuous u.periodic).mpr
  refine ((u.summable (by norm_num : 4 ≤ 4)).mul_left (size 4 f)).of_nonneg_of_le
    (fun _ => sq_nonneg _) ?_
  intro k
  rw [sq]
  exact mul_le_mul_of_nonneg_right (u.coeff (by norm_num : 4 ≤ 4) k)
    (summand_nonneg _ _ _)

theorem Fourth.series (u : Fourth f) (q : Plane) :
    HasSum (fun k => loadCoeff f k * faceWave k q) (f q : ℂ) := by
  obtain ⟨x,rfl⟩ := u.represent
  simp only [loadCoeff_synthesis (by norm_num : 4 ≤ 4),synthesis_complex]
  exact (harmonicTerm_sum (by norm_num : 4 ≤ 4) x q).hasSum

/-- Absolute convergence for every derivative through order four follows
from the one fourth-moment assumption on the coefficients. -/
theorem Fourth.smooth (u : Fourth f) : ContDiff ℝ 4 f := by
  let Y := fun k => loadCoeff f k • faceWave k
  have a : ContDiff ℝ 4 (fun q => ∑' k, Y k q) := by
    refine contDiff_tsum (𝕜 := ℝ) (N := 4)
      (v := fun n k => Frequency.R k 0 ^ n * ‖loadCoeff f k‖)
      (fun k => (faceWave_smooth k).const_smul (loadCoeff f k)) (fun n h => u.summable (by exact_mod_cast h)) ?_
    intro n k q _
    unfold Y
    rw [iteratedFDeriv_const_smul_apply (faceWave_smooth k).contDiffAt,norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_right (faceWave_bound k n q) (norm_nonneg _)
  have e : f = Complex.reCLM ∘ (fun q => ∑' k, Y k q) := by
    funext q
    change f q = (∑' k, loadCoeff f k * faceWave k q).re
    rw [(u.series q).tsum_eq,Complex.ofReal_re]
  exact e.symm ▸ Complex.reCLM.contDiff.comp a

theorem Fourth.value (u : Fourth f) (q : Plane) : ‖f q‖ ≤ size 1 f := by
  have h := u.series q
  rw [←Complex.norm_real,←h.tsum_eq]
  apply (norm_tsum_le_tsum_norm h.summable.norm).trans
  apply h.summable.norm.tsum_le_tsum _ (u.summable (by norm_num : 1 ≤ 4))
  intro k
  rw [norm_mul,faceWave_norm,mul_one,pow_one]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le ..)

theorem Fourth.change (u : Fourth f) (x y : Plane) :
    ‖f x - f y‖ ≤ size 1 f * ‖x-y‖ := by
  have h := (u.series x).sub (u.series y)
  rw [←Complex.norm_real,Complex.ofReal_sub,←h.tsum_eq]
  apply (norm_tsum_le_tsum_norm h.summable.norm).trans
  unfold FiniteLift.size
  rw [←tsum_mul_right]
  apply h.summable.norm.tsum_le_tsum _ ((u.summable (by norm_num : 1 ≤ 4)).mul_right _)
  intro k
  simp only [←mul_sub,norm_mul,pow_one]
  exact (mul_le_mul_of_nonneg_left (wave_change k x y) (norm_nonneg _)).trans_eq
    (by ring)

theorem Fourth.derivative (u : Fourth f) (q : Plane) :
    ‖fderiv ℝ f q‖ ≤ size 1 f :=
  norm_fderiv_le_of_lipschitz ℝ (x₀:=q) (C:=⟨size 1 f,size_nonneg _ _⟩)
    (lipschitzWith_iff_norm_sub_le.mpr u.change)

end Audit
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
