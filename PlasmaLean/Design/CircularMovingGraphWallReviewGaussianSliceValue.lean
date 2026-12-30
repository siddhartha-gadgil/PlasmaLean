/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewGaussianIdentify
public import PlasmaLean.Design.CircularMovingGraphWallReviewGaussianWeakTrace

/-! # Identifying the half-order solution on every noncentral normal slice -/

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

variable {i : CurvedFace} {N : Set Space} {d : ℝ} {χ : ℝ → ℝ}
  {g : Label}

theorem periodic_raw (χ : ℝ → ℝ) (a : FaceMode → ℂ) (t : ℝ) :
    Periodic (fun q => collar χ a (t,q)) := by
  have p (k) : FacePeriodic (faceWave k) := by
    rw [← show facePoly {k} (fun _ => 1) = faceWave k by funext q; simp [facePoly] ]
    exact polynomial_periodic _ _
  constructor
  · intro x y
    have e (k) : mode a k (t,x+2*π,y) = mode a k (t,x,y) :=
      congrArg (fun w => a k • (gauss (halfWeight k*t) • w)) ((p k).1 x y)
    simp only [collar,raw,e]
  intro x y
  have e (k) : mode a k (t,x,y+2*π) = mode a k (t,x,y) :=
    congrArg (fun w => a k • (gauss (halfWeight k*t) • w)) ((p k).2 x y)
  simp only [collar,raw,e]

theorem Finite.slice (a : Finite g) (h : Zone i N d) (χ : ℝ → ℝ) (q : Plane)
    {t : ℝ} (nz : t ≠ 0) (small : |t| < 2*d) :
    ∃ y : ℂ, HasSum (fun k => Gaussian.coeff χ (loadCoeff g) t k * faceWave k q) y ∧
      extend i d χ (loadCoeff g) (i.toTestFace.map q + t • i.N q) = y.re := by
  have m : HasSum (fun k => mode (loadCoeff g) k (-t,q)) (raw (loadCoeff g) (-t,q)) :=
    (a.away (p := (-t,q)) (neg_ne_zero.mpr nz)).hasSum
  have e : i.toTestFace.map q + t • i.N q = i.tube (-t,q) := by
    simp [CurvedFace.tube,CurvedFace.ray]
  rw [e,extend,h.local_value (periodic_raw _ _) _ (by simpa)]
  refine ⟨χ t • raw (loadCoeff g) (-t,q),?_,?_⟩
  · have eq : (fun k => Gaussian.coeff χ (loadCoeff g) t k * faceWave k q) =
        fun k => χ t • mode (loadCoeff g) k (-t,q) := by
      funext k
      change _ = χ t • (loadCoeff g k * (gauss (halfWeight k * -t) • faceWave k q))
      simp only [Gaussian.coeff,Complex.real_smul,standard,gauss,Complex.ofReal_mul,mul_neg,neg_sq]
      ring
    rw [eq]
    exact m.const_smul _
  simp [collar,χrev]

end HalfAudit.Gaussian
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
