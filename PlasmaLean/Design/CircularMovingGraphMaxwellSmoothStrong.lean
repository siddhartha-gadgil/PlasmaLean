/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothUnit
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Analysis.Convex.TotallyBounded
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-! # Strong convergence of normalized Maxwell averages -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate ContDiff

namespace Kernel


open Metric
open scoped ENNReal


theorem blend_close {k : Kernel} {h ε : ℝ} (p : k.UnitAt h) (U V : State)
    (d : ∀ x : Space, ‖x‖ < h → ‖moved x U - V‖ ≤ ε) :
    ‖k.blend U - V‖ ≤ ε := by
  have i : Integrable k.f := k.smooth.continuous.integrable_of_hasCompactSupport k.compact
  have a : (∫ x, k.f x • V) = V := by rw [integral_smul_const,p.mass,one_smul]
  unfold blend
  rw [← a,← integral_sub (k.blend_int U) (i.smul_const V)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have b := ((k.blend_int U).sub (i.smul_const V)).norm
  change Integrable (fun x => ‖k.f x • moved x U - k.f x • V‖) at b
  refine (integral_mono b (i.mul_const ε) (fun x => ?_)).trans_eq ?_
  · rw [← smul_sub,norm_smul,Real.norm_of_nonneg (p.pos x)]
    by_cases l : ‖x‖ < h
    · exact mul_le_mul_of_nonneg_left (d x l) (p.pos x)
    simp [p.radius x (le_of_not_gt l)]
  rw [integral_mul_const,p.mass,one_mul]

/-- Both the regularizer and the field can vary. No derivative or kernel
L² norm enters the limit. -/
theorem blend_tendsto {ι : Type*} {l : Filter ι} {k : ι → Kernel} {h : ι → ℝ}
    {U : ι → State} {V : State}
    (p : ∀ i, (k i).UnitAt (h i)) (d : Tendsto h l (𝓝 0)) (a : Tendsto U l (𝓝 V)) :
    Tendsto (fun i => (k i).blend (U i)) l (𝓝 V) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε e
  obtain ⟨δ,t,j⟩ := Metric.continuousAt_iff.mp
    (moved_cont.continuousAt (x := ((0:Space),V))) (ε/2) (half_pos e)
  filter_upwards [d.eventually (gt_mem_nhds t),Metric.tendsto_nhds.mp a δ t] with i b c
  rw [dist_eq_norm]
  refine (blend_close (p i) _ _ (ε:=ε/2) ?_).trans_lt (half_lt_self e)
  intro x z
  have y : dist (x,U i) ((0:Space),V) < δ := by
    rw [Prod.dist_eq,dist_zero_right]
    exact max_lt (z.trans b) c
  simpa only [moved_zero, dist_eq_norm] using (j y).le

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
