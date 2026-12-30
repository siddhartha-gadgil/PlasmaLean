/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewFConjugate
public import PlasmaLean.Design.CircularMovingGraphWallReviewFGate
public import PlasmaLean.Design.CircularMovingGraphWallReviewFParts

/-! # Localized integrable weak transport tests -/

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

variable {L : ℝ≥0} {b u q : Space → Space} {φ : Space → ℝ}

def flux (b u q : Space → Space) (φ : Space → ℝ) (x : Space) :=
  (fderiv ℝ φ x (b x) + φ x * fieldDiv b x) • u x + φ x • q x

theorem integrable_flux (h : LipschitzWith L b)
    (mu : MemLp u 2 (volume.restrict H)) (mq : MemLp q 2 (volume.restrict H))
    (c : ContDiff ℝ 1 φ) (k : HasCompactSupport φ) :
    Integrable (flux b u q φ) (volume.restrict H) := by
  have i := mu.locallyIntegrable (by norm_num)
  have j := mq.locallyIntegrable (by norm_num)
  have z := i.integrable_smul_left_of_hasCompactSupport c.continuous k
  have w := z.bdd_smul _ (div_measurable b).aestronglyMeasurable
    (Filter.Eventually.of_forall (div_bound h))
  have a := i.integrable_smul_left_of_hasCompactSupport
    ((c.continuous_fderiv one_ne_zero).clm_apply h.continuous) (tested_compact k b)
  have d := j.integrable_smul_left_of_hasCompactSupport c.continuous k
  refine ((a.add w).add d).congr ?_
  filter_upwards with x
  change fderiv ℝ φ x (b x) • u x + fieldDiv b x • (φ x • u x) + φ x • q x = _
  simp only [flux,add_smul,smul_smul,mul_comm]

theorem Tangent.integrable (h : Tangent L b)
    (mu : MemLp u 2 (volume.restrict H)) (mq : MemLp q 2 (volume.restrict H))
    (c : ContDiff ℝ 1 φ) (k : HasCompactSupport φ) :
    Integrable (flux b u q φ) (volume.restrict H) := by
  apply (integrable_flux h.lipschitz mu mq c k).congr
  filter_upwards [ae_restrict_mem open_H.measurableSet] with x hx
  simp only [flux,flip_in hx,inner_div b hx]

theorem flux_gate (b u q : Space → Space) (t : ℝ) (c : ContDiff ℝ 1 φ) (x : Space) :
    flux b u q (gate t * φ) x = gate t x • flux b u q φ x +
      fderiv ℝ (gate t) x (b x) • (φ x • u x) := by
  simp only [flux,fderiv_mul ((gate_regular t).differentiable one_ne_zero x)
    (c.differentiable one_ne_zero x),Pi.mul_apply]
  change (gate t x * fderiv ℝ φ x (b x) + φ x * fderiv ℝ (gate t) x (b x)
    + gate t x * φ x * fieldDiv b x) • u x + (gate t x * φ x) • q x = _
  module

end Friedrichs
end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
