/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothSource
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

/-- Smoothed force, evaluated in physical space. -/
def observe (U : State) (y : Space) := ∫ x, k.f (y-x) • U x

theorem observe_int (U : State) (y : Space) :
    Integrable (fun x => k.f (y-x) • U x) := by
  have m : MemLp (fun x => k.f (x-y)) 2 volume :=
    ((k.smooth.continuous.memLp_of_hasCompactSupport k.compact).comp_measurePreserving
      (measurePreserving_sub_right volume y))
  apply (m.norm.integrable_mul (Lp.memLp U).norm).mono'
    ((k.smooth.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable U))
  filter_upwards with x
  change ‖k.f (y-x) • U x‖ ≤ _
  rw [norm_smul,Pi.mul_apply,← k.even (y-x),neg_sub]

theorem observe_pair (U : State) (y : Space) (v : Fiber) :
    inner ℂ (k.shift y v) U = inner ℂ v (k.observe U y) := by
  rw [L2.inner_def,observe,← integral_inner (k.observe_int U y)]
  apply integral_congr_ae
  filter_upwards [k.shift_ae y v] with x h
  rw [h,← k.even (y-x),neg_sub,← Complex.coe_smul,← Complex.coe_smul,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal]

theorem observe_bound (U : State) (y : Space) :
    ‖k.observe U y‖ ≤ k.size * ‖U‖ := by
  by_cases h : k.observe U y = 0
  · rw [h,norm_zero,size]
    positivity
  have w := norm_inner_le_norm (𝕜:=ℂ) (k.shift y (k.observe U y)) U
  rw [observe_pair,shift_norm,inner_self_eq_norm_sq_to_K] at w
  simp only [norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at w
  exact le_of_mul_le_mul_left (by nlinarith only [w]) (norm_pos_iff.mpr h)

theorem work (J : Current) (U : State) :
    inner ℂ U (k.source J) = ∫ y, inner ℂ (k.observe U y) (J y) := by
  rw [source,← integral_inner (k.shift_integrable J)]
  apply integral_congr_ae
  filter_upwards with y
  rw [← inner_conj_symm,observe_pair,inner_conj_symm]

theorem observe_joint : Continuous (fun p : Space × State => k.observe p.2 p.1) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 6 => ℂ)).comp
    (f := fun p : Space × State => (k.observe p.2 p.1).ofLp)
  apply continuous_pi
  intro i
  have h (p : Space × State) :
      k.observe p.2 p.1 i = inner ℂ (k.shift p.1 (EuclideanSpace.single i 1)) p.2 := by
    rw [observe_pair]
    simp
  simp_rw [h]
  exact (k.shift_cont.comp₂ continuous_fst continuous_const).inner continuous_snd

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
