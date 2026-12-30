/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewGaussianSmooth
public import PlasmaLean.Design.CircularMovingGraphWallReviewGaussianFlat

/-! # Absolute Fourier synthesis on the collar for smooth labels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace HalfAudit.Gaussian
open Metric
open scoped ENNReal NNReal

def mode (a : FaceMode → ℂ) (k : FaceMode) : BoxPoint → ℂ :=
  a k • dampedWave gauss k

def raw (a : FaceMode → ℂ) (p : BoxPoint) := ∑' k, mode a k p

def collar (χ : ℝ → ℝ) (a : FaceMode → ℂ) (p : BoxPoint) :=
  χ p.1 * (raw a p).re

def rapid (a : FaceMode → ℂ) :=
  ∀ n : ℕ, Summable (fun k => Frequency.R k 0 ^ n * ‖a k‖)

variable {a : FaceMode → ℂ} {χ : ℝ → ℝ} {d : ℝ}

theorem mode_regular (a : FaceMode → ℂ) (k : FaceMode) : ContDiff ℝ ∞ (mode a k) :=
  (dampedWave_smooth gauss_smooth k).const_smul (a k)

theorem rapid.bound (h : rapid a) :
    ∃ B : ℕ → FaceMode → ℝ, (∀ n, Summable (B n)) ∧
      ∀ n k x, ‖iteratedFDeriv ℝ n (mode a k) x‖ ≤ B n k := by
  obtain ⟨C,_,b⟩ := dampedWave_bound
  refine ⟨fun n k => C n * (Frequency.R k 0 ^ n * ‖a k‖),fun n => (h n).mul_left _,?_⟩
  intro n k p
  rw [mode,iteratedFDeriv_const_smul_apply
    ((dampedWave_smooth gauss_smooth k).of_le (by simp)).contDiffAt,norm_smul]
  exact (mul_le_mul_of_nonneg_left (b n k p) (norm_nonneg _)).trans_eq (by ring)

theorem rapid.smooth (h : rapid a) : ContDiff ℝ ∞ (raw a) := by
  obtain ⟨B,m,q⟩ := h.bound
  exact contDiff_tsum (v := B) (mode_regular a) (fun n _ => m n) (fun n k x _ => q n k x)

theorem rapid.sum (h : rapid a) (p : BoxPoint) : HasSum (fun k => mode a k p) (raw a p) := by
  obtain ⟨B,m,q⟩ := h.bound
  exact ((m 0).of_norm_bounded (fun k => by simpa using q 0 k p)).hasSum

theorem rapid.sum_deriv (h : rapid a) (p : BoxPoint) :
    HasSum (fun k => fderiv ℝ (mode a k) p) (fderiv ℝ (raw a) p) := by
  obtain ⟨B,m,q⟩ := h.bound
  have d (k x) : ‖fderiv ℝ (mode a k) x‖ ≤ B 1 k := by simpa using q 1 k x
  unfold raw
  rw [fderiv_tsum_apply (m 1) (fun k => (mode_regular a k).differentiable (by simp))
    d (h.sum p).summable]
  exact ((m 1).of_norm_bounded (fun k => d k p)).hasSum

theorem rapid.regular (h : rapid a) (z : Cut χ d) :
    ContDiff ℝ ∞ (collar χ a) :=
  (z.regular.comp contDiff_fst).mul (Complex.reCLM.contDiff.comp h.smooth)

end HalfAudit.Gaussian
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
