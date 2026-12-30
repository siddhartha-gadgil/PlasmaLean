/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewFDefect
public import PlasmaLean.Design.CircularMovingGraphWallReviewFCancel

/-! # A commutator identity without derivatives of the L² input -/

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

variable {L : ℝ≥0} {K : Space → ℝ} {b u q : Space → Space}

def advect (b u : Space → Space) (x : Space) := fderiv ℝ u x (b x)

theorem Along.commutator (h : Along univ b u q) (l : LipschitzWith L b)
    (mu : MemLp u 2 volume) (mq : MemLp q 2 volume)
    (c : ContDiff ℝ 1 K) (k : HasCompactSupport K) (x : Space) :
    advect b (smooth K u) x - smooth K q x = ∫ y, defect K b x y • u y := by
  have j := defect_times l c k mu x
  have a := smooth_integrable mq c.continuous k x
  let T := ContinuousLinearMap.apply ℝ Space (b x)
  have d : Integrable (fun y => fderiv ℝ K (x-y) (b x) • u y) :=
    T.integrable_comp (smooth_differential mu c k x).2
  have e := h (test K x) (test_regular c x) (test_compact k x) (subset_univ _)
  rw [setIntegral_univ] at e
  rw [advect,smooth_apply mu c k,smooth,sub_eq_iff_eq_add]
  symm
  apply sub_eq_zero.mp
  have ja : Integrable (fun y => defect K b x y • u y + K (x-y) • q y) := j.add a
  rw [← integral_add j a,← integral_sub ja d,← e]
  apply integral_congr_ae
  filter_upwards with y
  simp only [defect,map_sub,test_deriv c,test,add_smul,sub_smul,neg_smul]
  abel

theorem Along.error (h : Along univ b u q) (l : LipschitzWith L b)
    (mu : MemLp u 2 volume) (mq : MemLp q 2 volume)
    (c : ContDiff ℝ 1 K) (k : HasCompactSupport K) (x : Space)
    {w : Space → ℝ} (p : Continuous w) (kw : HasCompactSupport w)
    (a : ∀ y, ‖defect K b x y‖ ≤ w (x-y)) :
    ‖advect b (smooth K u) x - smooth K q x‖ ≤ ∫ y, w y * ‖u (x-y) - u x‖ := by
  obtain ⟨i,j⟩ := defect_integrable l c k x
  have d := cancel mu p kw x a i (defect_times l c k mu x)
  rw [j,zero_smul,sub_zero] at d
  rw [h.commutator l mu mq c k]
  exact d

end Friedrichs
end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
