/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchSup

/-! # Matrix kernels for the mixed material action -/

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

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

variable {D W : Set Space} {B V X Y Z : Space → Space} {x : Space} {R Q : ℝ → Space ≃ₜ Space}
    {s t μ p q γ : ℝ} {L K : Matrix}
open scoped ShapeCoefficient


def matrixGram (A : Matrix) : Matrix := A.det⁻¹ • A.adjoint.comp A

/-- Keep the independent test gradient as a free linear argument. -/
def kernel (A : Matrix) : Matrix →L[ℝ] Matrix :=
  let J := ContinuousLinearMap.compL ℝ Space Space Space
  let halfTrace : Matrix →L[ℝ] ℝ := ((2:ℝ)⁻¹ • TauCeti.traceCLM ℝ Space).comp (J.flip A.inverse)
  A.det⁻¹ • (J A.adjoint - halfTrace.smulRight
    (A.adjoint.comp A))

theorem kernel_apply (A L : Matrix) :
    kernel A L = A.det⁻¹ • (A.adjoint.comp L - (divOp (L.comp A.inverse)/2) •
      A.adjoint.comp A) := by
  rw [← trace_eq_div,div_eq_inv_mul]
  rfl

variable {A : Matrix} {n : ℕ∞ω}

theorem gram_regular (j : A.det ≠ 0) : ContDiffAt ℝ n matrixGram A := by
  let adj : Matrix →L[ℝ] Matrix :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  have d : ContDiffAt ℝ n (fun A : Matrix => A.det) A :=
    ContinuousLinearMap.contDiff_det.contDiffAt
  exact (d.inv j).smul (adj.contDiff.contDiffAt.clm_comp contDiffAt_id)

theorem compose_regular (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ContDiff ℝ n (fun A : E →L[ℝ] E => ContinuousLinearMap.compL ℝ E E E A) :=
  (ContinuousLinearMap.compL ℝ E E E).contDiff

theorem scale_regular {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Matrix → ℝ} {g : Matrix → E} (a : ContDiffAt ℝ n f A)
    (b : ContDiffAt ℝ n g A) : ContDiffAt ℝ n (fun x => f x • g x) A :=
  a.smul b

set_option maxHeartbeats 400000 in
theorem kernel_regular (j : A.det ≠ 0) (h : A.IsInvertible) : ContDiffAt ℝ n kernel A := by
  let adj : Matrix →L[ℝ] Matrix :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  let J := ContinuousLinearMap.compL ℝ Space Space Space
  let tr : Matrix →L[ℝ] ℝ := (2:ℝ)⁻¹ • TauCeti.traceCLM ℝ Space
  have d : ContDiffAt ℝ n (fun A : Matrix => A.det) A :=
    ContinuousLinearMap.contDiff_det.contDiffAt
  have b := adj.contDiff.contDiffAt (n:=n) (x:=A)
  have e := (contDiffAt_const (c:=tr)).clm_comp
    (J.flip.contDiff.contDiffAt.comp A (h.contDiffAt_map_inverse (n:=n)))
  have v : ContDiffAt ℝ n (fun A : Matrix => (tr.comp (J.flip A.inverse)).smulRight
      (A.adjoint.comp A)) A := e.smulRight (b.clm_comp contDiffAt_id)
  have c : ContDiffAt ℝ n (fun A : Matrix => J A.adjoint) A := (compose_regular Space).contDiffAt.comp A b
  have w := c.sub v
  have z := scale_regular (E:=Matrix →L[ℝ] Matrix) (d.inv j) w
  exact z

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
