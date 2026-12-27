/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothStrong
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Analysis.Convex.TotallyBounded
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-! # Identification of the strong Maxwell averages with the physical observations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate ContDiff

namespace Kernel


open Metric
open scoped ENNReal


variable (k : Kernel)

/-- The observation is locally absolutely integrable in observation and
translation coordinates, even when the state has only finite energy. -/
theorem mix_int (U : State) {s : Set Space} (p : volume s < ⊤) :
    Integrable (Function.uncurry (fun x y => k.f y • U (x-y)))
      ((volume.restrict s).prod volume) := by
  let g := fun x y : Space => ‖k.f y‖ * ‖U (x-y)‖^2
  have m := k.smooth.continuous.measurable
  have n := (Lp.stronglyMeasurable U).measurable
  have i : Integrable (fun x => ‖k.f x‖) :=
    (k.smooth.continuous.integrable_of_hasCompactSupport k.compact).norm
  have j : Integrable (Function.uncurry g) (volume.prod volume) := by
    apply (integrable_prod_iff' (show AEStronglyMeasurable (Function.uncurry g)
      (volume.prod volume) from by
        apply Measurable.aestronglyMeasurable
        unfold Function.uncurry g
        fun_prop)).mpr
    constructor
    · filter_upwards with y
      change Integrable (fun x => ‖k.f y‖ * ‖U (x-y)‖^2)
      apply Integrable.const_mul
      apply (sq_int (moved y U)).congr
      filter_upwards [moved_ae y U] with x e
      rw [e]
    apply (i.mul_const (∫ x, ‖U x‖^2)).congr
    filter_upwards with y
    simp only [Function.uncurry,g,Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _)),
      integral_const_mul, integral_sub_right_eq_self (fun x => ‖U x‖^2)]

  have j' : Integrable (Function.uncurry g) ((volume.restrict s).prod volume) :=
    j.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have a : Integrable (fun _ : Space => (1:ℝ)) (volume.restrict s) := integrableOn_const p.ne
  have l : AEStronglyMeasurable (Function.uncurry (fun x y => k.f y • U (x-y)))
      ((volume.restrict s).prod volume) := by
    apply Measurable.aestronglyMeasurable
    unfold Function.uncurry
    fun_prop
  apply ((a.mul_prod i).add j').mono' l
  filter_upwards with z
  change ‖k.f z.2 • U (z.1-z.2)‖ ≤ 1 * ‖k.f z.2‖ + ‖k.f z.2‖ * ‖U (z.1-z.2)‖^2
  rw [norm_smul,one_mul,← mul_one_add]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖U (z.1-z.2)‖-1)]) (norm_nonneg _)

theorem blend_ae (U : State) : ∀ᵐ x, k.blend U x = ∫ y, k.f y • U (x-y) := by
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun s _ h => ?_)
    (fun s _ h => (k.mix_int U h).integral_prod_left) ?_
  · have : IsFiniteMeasure (volume.restrict s) := by
      constructor
      simpa using h
    exact ((Lp.memLp (k.blend U)).restrict s).integrable (by norm_num)
  intro s hs p
  rw [integral_integral_swap (k.mix_int U p)]
  apply ext_inner_left ℂ
  intro v
  rw [← L2.inner_indicatorConstLp_eq_inner_setIntegral ℂ hs p.ne,blend,
    ← integral_inner (k.blend_int U),
    ← integral_inner (show Integrable (fun y => ∫ x in s, k.f y • U (x-y)) volume from
      (k.mix_int U p).integral_prod_right)]
  apply integral_congr_ae
  filter_upwards with y
  rw [L2.inner_indicatorConstLp_eq_inner_setIntegral]
  congr 1
  apply integral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [Lp.coeFn_smul (k.f y) (moved y U), moved_ae y U] with x a c
  rw [a,Pi.smul_apply,c]

theorem blend_observe (U : State) : ⇑(k.blend U) =ᵐ[volume] k.observe U := by
  filter_upwards [k.blend_ae U] with x a
  rw [a,observe]
  have j := integral_sub_left_eq_self (fun y => k.f y • U (x-y)) volume x
  simpa only [sub_sub_cancel] using j.symm

theorem source_eq_blend {J : Current} {V : State} (e : ⇑J =ᵐ[volume] V) :
    k.source J = k.blend V := by
  apply Lp.ext
  filter_upwards [k.source_ae J,k.blend_observe V] with x a b
  rw [a,b,observe]
  exact integral_congr_ae (e.mono fun y p => congrArg (fun w => k.f (x-y) • w) p)

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
