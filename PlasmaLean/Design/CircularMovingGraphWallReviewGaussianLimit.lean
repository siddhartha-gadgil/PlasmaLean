/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewGaussianSeries

/-! # Limits of the classical first derivatives of the cylinder series -/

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

def block (S : Finset FaceMode) (a : FaceMode → ℂ) (p : BoxPoint) :=
  ∑ k ∈ S, mode a k p

def pad (χ : ℝ → ℝ) (F : BoxPoint → ℂ) (p : BoxPoint) := χ p.1 • F p

theorem sheet_eq (χ : ℝ → ℝ) (S : Finset FaceMode) (a : FaceMode → ℂ) :
    Function.uncurry (sheet χ S a) = pad χ (block S a) := by
  funext p
  unfold Function.uncurry sheet facePoly pad block
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change ↑(window χ (halfWeight k) p.1) * a k * faceWave k p.2 =
    χ p.1 • (a k * (gauss (halfWeight k * p.1) • faceWave k p.2))
  simp only [Complex.real_smul,window,Frequency.profile,Complex.ofReal_mul]
  ring

variable {a : FaceMode → ℂ} {χ : ℝ → ℝ} {d : ℝ}

theorem regular_block (S : Finset FaceMode) (a : FaceMode → ℂ) :
    ContDiff ℝ ∞ (block S a) :=
  ContDiff.sum (fun k _ => mode_regular a k)

theorem rapid.block_deriv (h : rapid a) (p v : BoxPoint) :
    Tendsto (fun S => fderiv ℝ (block S a) p v) atTop (𝓝 (fderiv ℝ (raw a) p v)) := by
  have b : Tendsto (fun S => fderiv ℝ (block S a) p) atTop (𝓝 (fderiv ℝ (raw a) p)) := by
    apply (show Tendsto _ _ _ from h.sum_deriv p).congr'
    filter_upwards with S
    exact (fderiv_fun_sum (fun k _ => (mode_regular a k).differentiable (by simp) p)).symm
  exact ((ContinuousLinearMap.apply ℝ ℂ v).continuous.tendsto _).comp b

theorem pad_derivative {F : BoxPoint → ℂ} (h : Cut χ d)
    (c : ContDiff ℝ ∞ F) (p v : BoxPoint) :
    fderiv ℝ (pad χ F) p v =
      χ p.1 • fderiv ℝ F p v + fderiv ℝ (χ ∘ Prod.fst : BoxPoint → ℝ) p v • F p := by
  change fderiv ℝ (fun x => (χ ∘ Prod.fst) x • F x) p v = _
  rw [fderiv_fun_smul ((h.regular.comp contDiff_fst).differentiable (by simp) p)
    (c.differentiable (by simp) p)]
  rfl

theorem rapid.pointwise (h : rapid a) (χ : ℝ → ℝ) (p : BoxPoint) :
    Tendsto (fun S => sheet χ S a p.1 p.2) atTop (𝓝 (pad χ (raw a) p)) := by
  refine ((show Tendsto (fun S => block S a p) _ _ from h.sum p).const_smul (χ p.1)).congr' ?_
  filter_upwards with S
  exact (congrFun (sheet_eq χ S a) p).symm

theorem rapid.derivative (h : rapid a) (z : Cut χ d) (p v : BoxPoint) :
    Tendsto (fun S => fderiv ℝ (Function.uncurry (sheet χ S a)) p v)
      atTop (𝓝 (fderiv ℝ (pad χ (raw a)) p v)) := by
  simp only [sheet_eq,pad_derivative z (regular_block _ _),pad_derivative z h.smooth]
  exact ((h.block_deriv p v).const_smul _).add
    ((show Tendsto (fun S => block S a p) _ _ from h.sum p).const_smul _)

theorem rapid.first (h : rapid a) (z : Cut χ d) (p : BoxPoint) :
    Tendsto (fun S => boxFirst (sheet χ S a) p) atTop
      (𝓝 (boxFirst (Function.curry (pad χ (raw a))) p)) :=
  ((((h.derivative z p (1,0)).norm.pow 2).add
    ((h.derivative z p (0,1,0)).norm.pow 2)).add
    ((h.derivative z p (0,0,1)).norm.pow 2)).add ((h.pointwise χ p).norm.pow 2)

end HalfAudit.Gaussian
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
