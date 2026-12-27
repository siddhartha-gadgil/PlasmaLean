/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothPointwise
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Analysis.Convex.TotallyBounded
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-! # Spatial regularization of Maxwell feedback -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate ContDiff

namespace Kernel
variable (k : Kernel)

def action : Fiber →L[ℝ] ℝ →L[ℝ] Fiber := (ContinuousLinearMap.lsmul ℝ ℝ).flip

theorem observe_smooth (U : State) : ContDiff ℝ ∞ (k.observe U) :=
  k.compact.contDiff_convolution_right action
    ((Lp.memLp U).locallyIntegrable (by norm_num)) k.smooth

theorem source_smooth (J : Current) :
    ∃ f : Space → Fiber, ContDiff ℝ ∞ f ∧ (∀ᵐ x, k.source J x = f x) :=
  ⟨convolution (⇑J) k.f action volume, k.compact.contDiff_convolution_right action
    (L1.integrable_coeFn J).locallyIntegrable k.smooth,k.source_ae J⟩

def slopeSize := Real.sqrt (∫ x, ‖fderiv ℝ k.f x‖ ^ 2)

theorem slope_mem (x : Space) : MemLp (fun y => ‖fderiv ℝ k.f (x-y)‖) 2 volume := by
  let f := fun y => ‖fderiv ℝ k.f y‖
  have m : MemLp f 2 volume :=
    (k.smooth.continuous_fderiv (by simp)).norm.memLp_of_hasCompactSupport
      (k.compact.fderiv ℝ).norm
  have z := (measurePreserving_sub_right (volume : Measure Space) x)
  have r := (Measure.measurePreserving_neg volume).comp z
  simpa only [Function.comp_def,neg_sub,f] using m.comp_measurePreserving r

theorem slope_product (U : State) (x : Space) :
    ∫ y, ‖fderiv ℝ k.f (x-y)‖ * ‖U y‖ ≤ k.slopeSize * ‖U‖ := by
  have m := k.slope_mem x
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f:=fun y => ‖fderiv ℝ k.f (x-y)‖) (g:=fun y => ‖U y‖)
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _)
    (by simpa using m) (by simpa using (Lp.memLp U).norm)
  have j : ∫ y, ‖U y‖ ^ 2 = ‖U‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜:=ℂ) U,L2.inner_def,← integral_re (L2.integrable_inner _ _)]
    simp_rw [inner_self_eq_norm_sq]
  simpa only [Real.rpow_two,← Real.sqrt_eq_rpow,
    integral_sub_left_eq_self (fun y => ‖fderiv ℝ k.f y‖ ^ 2) volume x,j,
    Real.sqrt_sq (norm_nonneg _),slopeSize] using h

theorem observe_deriv (U : State) (x : Space) (v : Space) :
    fderiv ℝ (k.observe U) x v = ∫ y, (fderiv ℝ k.f (x-y) v) • U y := by
  have m := (Lp.memLp U).locallyIntegrable (by norm_num)
  have h := k.compact.hasFDerivAt_convolution_right action m
    (k.smooth.of_le (by simp)) x
  change fderiv ℝ (convolution (⇑U) k.f action volume) x v = _
  rw [h.fderiv,convolution_precompR_apply action m (k.compact.fderiv ℝ)
    (k.smooth.continuous_fderiv (by simp))]
  rfl

theorem slope_bound (U : State) (x : Space) :
    ‖fderiv ℝ (k.observe U) x‖ ≤ k.slopeSize * ‖U‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by unfold slopeSize; positivity)
  intro v
  rw [observe_deriv]
  refine (norm_integral_le_integral_norm _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (k.slope_product U x) (norm_nonneg v)))
  rw [← integral_mul_const]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (((k.slope_mem x).integrable_mul (Lp.memLp U).norm).mul_const _)
  filter_upwards with y
  rw [norm_smul,Pi.mul_apply,mul_right_comm _ ‖U y‖]
  exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
