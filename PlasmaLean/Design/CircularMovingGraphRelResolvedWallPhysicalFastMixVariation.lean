/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastMixMajor

/-! # Integrating the spatial interpolation cost at fixed position -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular

open Pulse.Exterior
namespace Streaming
variable {R C h A Q B t : ℝ} {S : Finset Space} {g : Space → Space → ℝ}
    {Y : Space → Pulse.Exterior.Profile} {x p : Space}
    (m : Mesh R h S g C)
    (sm : ∀ j i, ContDiff ℝ 1 (Y j i))

variable {L : ℝ}

include m in
theorem variation (z : Space) (ph : 0 < h) (a : 0 ≤ L)
    (u : ∀ x j, eLpNorm (value (Y x) t - value (Y j) t) 2 Species.μ ≤
      ENNReal.ofReal (L * dist x j)) :
    eLpNorm (variations S g Y t z) 2 Species.μ ≤ ENNReal.ofReal (C*L) := by
  unfold variations
  have r := m.slope z
  have l : ∑ j ∈ S, ‖fderiv ℝ (g j) z‖ * (L*h) ≤ C*L := by
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right r (by positivity : 0 ≤ L*h)).trans_eq ?_
    field_simp
  refine (eLpNorm_sum_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
    (le_trans ?_ (ENNReal.ofReal_le_ofReal l))
  rw [ENNReal.ofReal_sum_of_nonneg (fun j hj => by positivity)]
  refine Finset.sum_le_sum fun j hj => ?_
  by_cases q : z ∈ tsupport (g j)
  · have n := u j z
    have f : AEStronglyMeasurable (value (Y j) t - value (Y z) t) Species.μ := by
      by_contra w
      rw [eLpNorm_of_not_aestronglyMeasurable w] at n
      exact (not_le_of_gt ENNReal.ofReal_lt_top) n
    rw [eLpNorm_const_smul,eLpNorm_norm _ f,Real.eNorm_of_nonneg (norm_nonneg _),
      ENNReal.ofReal_mul (norm_nonneg _)]
    exact mul_le_mul_right (n.trans <| ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (by rw [dist_comm]; exact (m.near _ hj z q).1) a)) _
  · simp [fderiv_of_notMem_tsupport ℝ q]

end Streaming

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
