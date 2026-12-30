/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewFFlux

/-! # Removing the interior cutoff on a characteristic boundary -/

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

variable {L : ℝ≥0} {b u q : Space → Space}

/-- A tangential Lipschitz velocity permits arbitrary tests reaching the
plane, with no boundary trace assumption on the transported quantity. -/
theorem Along.across (r : Along H b u q) (h : Tangent L b)
    (mu : MemLp u 2 (volume.restrict H)) (mq : MemLp q 2 (volume.restrict H))
    (φ : Space → ℝ) (c : ContDiff ℝ 1 φ) (k : HasCompactSupport φ) :
    (∫ x in H, flux b u q φ x) = 0 := by
  obtain ⟨C,d⟩ := h.gate_bound
  let F := fun t => flux b u q (gate t * φ)
  have z : ∀ᶠ t in 𝓝[>] (0:ℝ), (∫ x in H, F t x) = 0 := by
    filter_upwards [eventually_mem_nhdsWithin] with t p
    exact r _ ((gate_regular t).mul c) k.mul_left
      (tsupport_mul_subset_left.trans (gate_inside p))
  have m := h.integrable mu mq c k
  have n := (mu.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
    c.continuous k
  have a : Tendsto (fun t => ∫ x in H, F t x) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x in H, flux b u q φ x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => ‖flux b u q φ x‖ + C * ‖φ x • u x‖) ?_ ?_ (m.norm.add (n.norm.const_mul C)) ?_
    · exact Eventually.of_forall (fun t =>
        (h.integrable mu mq ((gate_regular t).mul c) k.mul_left).aestronglyMeasurable)
    · filter_upwards [eventually_mem_nhdsWithin] with t p
      filter_upwards [ae_restrict_mem open_H.measurableSet] with x hx
      rw [show F t x = _ from flux_gate b u q t c x]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg _) (gate_norm t x)
      · rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (d t p x hx) (norm_nonneg _)
    · filter_upwards [ae_restrict_mem open_H.measurableSet] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [gate_limit hx] with t ht
      simp [F,flux_gate b u q t c x,ht.1,ht.2]
  exact tendsto_nhds_unique a (tendsto_const_nhds.congr' (EventuallyEq.symm z))

end Friedrichs
end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
