/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditShapeOutward

/-! # Sign and scale of the three Fréchet derivative blocks -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped Interval
namespace ShapeAudit

open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PhaseData Stress Metric Persist RotationSeries
open Frequency CoilControl.SmoothBoundary CurvedFace ShapeDerivative TraceProduct
open scoped RealInnerProductSpace ContDiff

variable {i o : CurvedFace} {h k : Label} {K : Set Space} [CompactSpace ↥K]
  {n : ℕ} {μ : ℝ}

variable {l p q : ℝ} {j : loopSpan K n μ}

namespace Values

variable (v : Values i o j) (l p q : ℝ)

theorem physical_smooth : ContDiffAt ℝ 1 (v.physical l p q) (0,j) := by
  have c := v.smooth l p q
  have w : ContDiffAt ℝ 1 (v.pressure l p q) (outward i l (0,j)) := by rwa [outward_base]
  have d : ContDiffAt ℝ 1 (outward i l) (0,j) := by unfold outward; fun_prop
  exact (w.comp _ d).const_smul (-(l^2/μ))

theorem physical_derivative :
    fderiv ℝ (v.physical l p q) (0,j) =
      (-(l^2/μ)) • ((fderiv ℝ (v.pressure l p q) (0,j)).comp (coordinates i l)) := by
  have e : coordinates i l (0,j) = (0,j) := outward_base i l j
  have a : HasFDerivAt (v.pressure l p q) (fderiv ℝ (v.pressure l p q) (0,j))
      (coordinates i l (0,j)) := by
    rw [e]
    exact ((v.smooth l p q).differentiableAt one_ne_zero).hasFDerivAt
  let g := coordinates (K := K) (n := n) (μ := μ) i l
  have t := ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ)
    (E := (Pair × ℝ) × loopSpan K n μ) (F := (Pair × ℝ) × loopSpan K n μ)
    (x := (0,j)) g
  exact ((a.comp (0,j) t).const_smul (-(l^2/μ))).fderiv

theorem physical_shape :
    shapePart (v.physical l p q) j = (l^2/μ) • shapePart (v.pressure l p q) j := by
  apply ContinuousLinearMap.ext
  intro x
  change fderiv ℝ (v.physical l p q) (0,j) ((x,0),0) =
    (l^2/μ) • fderiv ℝ (v.pressure l p q) (0,j) ((x,0),0)
  rw [v.physical_derivative]
  have e : coordinates i l (K := K) (n := n) (μ := μ) ((x,0),0) = (-1:ℝ) •
      (((x,0),0) : (Pair × ℝ) × loopSpan K n μ) := by
    change ((-x,(l*flowPeriod i)*0),0) = _
    rw [Prod.smul_mk,Prod.smul_mk,mul_zero,smul_zero,smul_zero,neg_one_smul]
  simp only [smul_apply,ContinuousLinearMap.comp_apply,e,map_smul,one_smul,neg_smul,smul_neg,neg_neg]

theorem physical_period :
    periodPart (v.physical l p q) j 1 =
      (-(l^2/μ)) • (l*flowPeriod i) • periodPart (v.pressure l p q) j 1 := by
  change fderiv ℝ (v.physical l p q) (0,j) ((0,1),0) =
    (-(l^2/μ)) • (l*flowPeriod i) • fderiv ℝ (v.pressure l p q) (0,j) ((0,1),0)
  rw [v.physical_derivative]
  have e : coordinates i l (K := K) (n := n) (μ := μ) ((0,1),0) =
      (l*flowPeriod i) • (((0,1),0) : (Pair × ℝ) × loopSpan K n μ) := by
    simp [coordinates,outward]
  simp only [smul_apply,ContinuousLinearMap.comp_apply,e,map_smul]

theorem physical_incident (w : loopSpan K n μ) :
    incidentPart (v.physical l p q) j w =
      (-(l^2/μ)) • incidentPart (v.pressure l p q) j w := by
  change fderiv ℝ (v.physical l p q) (0,j) (0,w) =
    (-(l^2/μ)) • fderiv ℝ (v.pressure l p q) (0,j) (0,w)
  rw [v.physical_derivative]
  have e : coordinates i l (0,w) = (0,w) := outward_base i l w
  simp only [smul_apply,ContinuousLinearMap.comp_apply,e]

end Values

end ShapeAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
