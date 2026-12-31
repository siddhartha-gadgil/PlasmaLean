/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastStrong

/-! # The time derivative of a radial comparison in the strong norm -/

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

def slopeWeight (χ : Weight) : Weight := fun i z => fderiv ℝ (χ i) z (1,0,0)

variable {χ : Weight}

theorem RadialTrial.slope_test (h : RadialTrial χ) : Test (slopeWeight χ) := by
  refine ⟨fun i => ((h.smooth i).continuous_fderiv one_ne_zero).clm_apply continuous_const,?_⟩
  intro i
  apply HasCompactSupport.of_support_subset_isCompact ((h.compact i).fderiv ℝ).isCompact
  intro x hx
  by_contra e
  exact hx (by simp [slopeWeight,image_eq_zero_of_notMem_tsupport e])

theorem RadialTrial.derivative (h : RadialTrial χ) (z : Phase) (s : ℝ) :
    HasDerivAt (fun t => eval χ t z) (timeSlope χ s z) s := by
  exact ((h.smooth z.2.1).differentiable one_ne_zero (s,z.1,z.2.2)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const s (z.1,z.2.2)))

theorem RadialTrial.difference (h : RadialTrial χ) (z : Phase) {C : ℝ}
    (b : ∀ t, |timeSlope χ t z| ≤ C) (t u : ℝ) (p : u ≠ 0) :
    |u⁻¹ • (eval χ (t+u) z - eval χ t z)| ≤ C := by
  have j := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (h.derivative z s).hasDerivWithinAt) (fun s _ => b s)
    (mem_univ t) (mem_univ (t+u))
  rw [add_sub_cancel_left] at j
  rw [← Real.norm_eq_abs,norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr p),mul_comm]
  exact j

theorem RadialTrial.curve_deriv (h : RadialTrial χ) (t : ℝ) :
    HasDerivAt (curve h.test) (curve h.slope_test t) t := by
  let F := fun (u : ℝ) => u⁻¹ • (eval χ (t+u) - eval χ t)
  have m (u : ℝ) : MemLp (F u) 2 ν :=
    ((eval_mem h.test _).sub (eval_mem h.test _)).const_smul _
  obtain ⟨b,p,w⟩ := eval_dominated h.slope_test
  have l : Tendsto (fun u => eLpNorm (F u - eval (slopeWeight χ) t) 2 ν)
      (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    refine strong_diff p (Eventually.of_forall fun u => (m u).aestronglyMeasurable)
      (eval_mem h.slope_test t).aestronglyMeasurable ?_ (w t) ?_
    · filter_upwards [self_mem_nhdsWithin] with u hu z
      exact h.difference z (fun a => w a z) t _ hu
    intro z
    exact hasDerivAt_iff_tendsto_slope_zero.mp (h.derivative z t)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  filter_upwards [Bound.exists_of_continuous (G:=fun u => F u - eval (slopeWeight χ) t)
    (Eventually.of_forall fun u => (m u).sub (eval_mem h.slope_test t)) l (half_pos e)]
    with u z
  refine (dist_of_bound ?_ (curve_ae h.slope_test t) z).trans_lt (half_lt_self e)
  filter_upwards [Lp.coeFn_smul (u⁻¹) (curve h.test (t+u)-curve h.test t),
    Lp.coeFn_sub (curve h.test (t+u)) (curve h.test t),curve_ae h.test (t+u),curve_ae h.test t]
    with r a b i j
  simp only [F,a,b,i,j,Pi.smul_apply,Pi.sub_apply]

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
