/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewGaussianEnergy

/-! # Exact Fourier energies on each normal slice -/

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

def sheet (χ : ℝ → ℝ) (S : Finset FaceMode) (a : FaceMode → ℂ) (t : ℝ) :=
  facePoly S (fun k => (window χ (halfWeight k) t : ℂ) * a k)

variable {χ : ℝ → ℝ} {d : ℝ}

theorem Cut.partial_smooth (h : Cut χ d) (S : Finset FaceMode) (a : FaceMode → ℂ) :
    ContDiff ℝ ∞ (Function.uncurry (sheet χ S a)) := by
  have c := h.regular
  unfold Function.uncurry sheet facePoly window Frequency.profile gauss
    faceWave CoilControl.Newton.wave embedPoint
  simp only [phaseK_apply,← Complex.ofRealCLM_apply]
  fun_prop

theorem Cut.partial_radial (h : Cut χ d) (S : Finset FaceMode) (a : FaceMode → ℂ) (t : ℝ) :
    (fun z => deriv (fun s => sheet χ S a s z) t) =
      facePoly S (fun k => ((deriv (window χ (halfWeight k)) t : ℝ) : ℂ) * a k) := by
  funext z
  have m (k : FaceMode) := (h.window_smooth (halfWeight k)).differentiable (by simp)
  exact (HasDerivAt.fun_sum (fun k (_ : k ∈ S) =>
    (((m k t).hasDerivAt.ofReal_comp).mul_const (a k)).mul_const (faceWave k z))).deriv

theorem Cut.slice (h : Cut χ d) (S : Finset FaceMode) (a : FaceMode → ℂ) (t : ℝ) :
    cylinderFirst (sheet χ S a) t =
      ∑ k ∈ S, ‖a k‖^2 * volumeCost (window χ (halfWeight k)) (halfWeight k) t := by
  rw [cylinderFirst,h.partial_radial,faceFirst]
  unfold sheet
  rw [face_dx,face_dx,face_parseval,face_parseval,face_parseval,face_parseval,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Complex.ofReal_one,Complex.ofReal_zero,mul_one,mul_zero,add_zero,zero_add,
    norm_mul,Complex.norm_I,one_mul,Complex.norm_intCast,mul_pow,sq_abs,
    Complex.norm_real,Real.norm_eq_abs,volumeCost]
  rw [show halfWeight k ^ 2 = 1+(k.1:ℝ)^2+(k.2:ℝ)^2 from Real.sq_sqrt (by positivity)]
  ring

end HalfAudit.Gaussian
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
