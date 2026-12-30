/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewFDerivative

/-! # Convolution commutes with weak divergence -/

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
namespace WallLinear
open WallClose

namespace Audit

namespace Friedrichs
open Metric Convolution
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Space → E} {K : Space → ℝ}

def test (K : Space → ℝ) (x y : Space) := K (x-y)

theorem test_regular (p : ContDiff ℝ 1 K) (x : Space) : ContDiff ℝ 1 (test K x) :=
  p.comp (contDiff_const.sub contDiff_id)

theorem test_compact (k : HasCompactSupport K) (x : Space) : HasCompactSupport (test K x) :=
  k.comp_homeomorph (Homeomorph.subLeft x)

theorem test_deriv (p : ContDiff ℝ 1 K) (x y v : Space) :
    fderiv ℝ (test K x) y v = -fderiv ℝ K (x-y) v := by
  have h : HasFDerivAt (fun y => x-y) (-ContinuousLinearMap.id ℝ Space) y :=
    (hasFDerivAt_id (𝕜 := ℝ) y).const_sub x
  have d := ((p.differentiable one_ne_zero (x-y)).hasFDerivAt.comp y h).fderiv
  change fderiv ℝ (K ∘ fun y => x-y) y v = _
  simp [d]

theorem smooth_integrable (m : MemLp u 2 volume) (p : Continuous K)
    (k : HasCompactSupport K) (x : Space) :
    Integrable (fun y => K (x-y) • u y) :=
  (m.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
    (p.comp (continuous_const.sub continuous_id)) (test_compact k x)

theorem Div.commutes {u : Space → Space} {d : Space → ℝ}
    (a : Div univ u d) (m : MemLp u 2 volume) (n : MemLp d 2 volume)
    (p : ContDiff ℝ 1 K) (k : HasCompactSupport K) :
    fieldDiv (smooth K u) = smooth K d := by
  funext x
  have h := a (test K x) (test_regular p x) (test_compact k x)
  have i := Mollify.trace.integrable_comp (smooth_differential m p k x).2
  simp only [kernelJet,Mollify.trace_right] at i
  have j := smooth_integrable n p.continuous k x
  simp only [smul_eq_mul] at j
  rw [smooth_divergence m p k]
  have a : Integrable (fun y => -fderiv ℝ K (x-y) (u y)) := i.neg
  simp only [setIntegral_univ,test_deriv p,test] at h
  rw [integral_add a j,integral_neg] at h
  exact neg_add_eq_zero.mp h

end Friedrichs
end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
