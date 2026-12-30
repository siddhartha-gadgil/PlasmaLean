/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewFBase

/-! # Differentiating the mollified field -/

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

/-- The derivative integrand of the convolution. -/
def kernelJet (K : Space → ℝ) (u : Space → E) (x y : Space) : Space →L[ℝ] E :=
  (fderiv ℝ K (x-y)).smulRight (u y)

theorem smooth_differential (m : MemLp u 2 volume) (p : ContDiff ℝ 1 K)
    (k : HasCompactSupport K) (x : Space) :
    HasFDerivAt (smooth K u) (∫ y, kernelJet K u x y) x ∧ Integrable (kernelJet K u x) := by
  let A : E →L[ℝ] ℝ →L[ℝ] E := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have mi := m.locallyIntegrable (by norm_num)
  exact ⟨k.hasFDerivAt_convolution_right A mi p x,
    (k.fderiv ℝ).convolutionExists_right
      (ContinuousLinearMap.precompR Space A) mi (p.continuous_fderiv one_ne_zero) x⟩

theorem smooth_regular (m : MemLp u 2 volume) (p : ContDiff ℝ ∞ K)
    (k : HasCompactSupport K) : ContDiff ℝ ∞ (smooth K u) := by
  let A : E →L[ℝ] ℝ →L[ℝ] E := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  exact k.contDiff_convolution_right (n := ⊤) A (m.locallyIntegrable (by norm_num)) p

theorem smooth_apply (m : MemLp u 2 volume) (p : ContDiff ℝ 1 K)
    (k : HasCompactSupport K) (x v : Space) :
    fderiv ℝ (smooth K u) x v = ∫ y, fderiv ℝ K (x-y) v • u y := by
  obtain ⟨d,h⟩ := smooth_differential m p k x
  rw [d.fderiv,ContinuousLinearMap.integral_apply h]
  rfl

theorem smooth_divergence {v : Space → Space} (m : MemLp v 2 volume)
    (p : ContDiff ℝ 1 K) (k : HasCompactSupport K) (x : Space) :
    fieldDiv (smooth K v) x = ∫ y, fderiv ℝ K (x-y) (v y) := by
  obtain ⟨d,h⟩ := smooth_differential m p k x
  change Mollify.trace _ = _
  rw [d.fderiv,← Mollify.trace.integral_comp_comm h]
  simp only [kernelJet,Mollify.trace_right]

end Friedrichs
end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
