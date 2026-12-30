/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewFAdvect
public import PlasmaLean.Design.CircularMovingGraphWallReviewFEnvelope

/-! # Strong Friedrichs approximation for the common graph norm -/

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

variable {L : ℝ≥0} {K : Space → ℝ} {b u q : Space → Space} {d : Space → ℝ}

theorem Profile.advection (a : Profile K) (l : LipschitzWith L b)
    (mu : MemLp u 2 volume) (mq : MemLp q 2 volume) (r : Along univ b u q) :
    Converges (fun t => advect b (smooth (dilate t K) u)) q := by
  obtain ⟨c,k,n⟩ := a.weighted L
  let e := fun t => advect b (smooth (dilate t K) u) - smooth (dilate t K) q
  have h : Tendsto (fun t => eLpNorm (e t) 2 volume) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    refine strong_of_dominated (a := e) mu c k n ?_ ?_
    · intro t p
      have du := smooth_regular mu (dilate_smooth t a.regular) (dilate_compact p a.compact)
      have dq := smooth_regular mq (dilate_smooth t a.regular) (dilate_compact p a.compact)
      exact ((du.continuous_fderiv (by simp)).clm_apply l.continuous
        ).aestronglyMeasurable.sub dq.continuous.aestronglyMeasurable
    · intro t p x
      exact r.error l mu mq (dilate_smooth t (a.regular.of_le (by simp)))
        (dilate_compact p a.compact) x (dilate_cont t c) (dilate_compact p k) (a.dominates l p x)
  have j := h.add (show Tendsto _ _ _ from (a.converges mq : Converges _ _))
  rw [zero_add] at j
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds j
    (fun _ => zero_le) ?_
  intro t
  have g := eLpNorm_add_le (μ := volume) (f := e t) (g := smooth (dilate t K) q - q)
    (by norm_num : 1 ≤ (2:ℝ≥0∞))
  rw [show e t + (smooth (dilate t K) q - q) = advect b (smooth (dilate t K) u) - q from
    sub_add_sub_cancel _ _ _] at g
  exact g

/-- Whole-space Friedrichs approximation. Neither bounded support of the
Lipschitz field nor radiality of the mollifier is needed for this part. -/
theorem Profile.whole (a : Profile K) (l : LipschitzWith L b)
    (mu : MemLp u 2 volume) (md : MemLp d 2 volume) (mq : MemLp q 2 volume)
    (h : Div univ u d) (r : Along univ b u q) :
    Converges (fun t => smooth (dilate t K) u) u ∧
    Converges (fun t => fieldDiv (smooth (dilate t K) u)) d ∧
    Converges (fun t => advect b (smooth (dilate t K) u)) q :=
  ⟨a.converges mu,a.divergence mu md h,a.advection l mu mq r⟩

end Friedrichs
end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
