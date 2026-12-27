/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothGradient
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

theorem spread_integrable (J : Current) {s : Set Space} (p : volume s < ⊤) :
    Integrable (Function.uncurry fun x y => k.f (x-y) • J y)
      ((volume.restrict s).prod volume) := by
  obtain ⟨M,hM⟩ := k.compact.exists_bound_of_continuous k.smooth.continuous
  have h : Integrable (fun _ : Space => M) (volume.restrict s) := integrableOn_const p.ne
  have e : Continuous (fun q : Space × Space => k.f (q.1-q.2)) :=
    k.smooth.continuous.comp (continuous_fst.sub continuous_snd)
  refine (h.smul_prod (L1.integrable_coeFn J)).mono
    (e.aestronglyMeasurable.smul ((Lp.aestronglyMeasurable J).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)) ?_
  filter_upwards with q
  simp only [Function.uncurry,norm_smul]
  exact mul_le_mul_of_nonneg_right ((hM _).trans (le_abs_self _)) (norm_nonneg _)

theorem source_ae (J : Current) : ∀ᵐ x, k.source J x = ∫ y, k.f (x-y) • J y := by
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun s _ h => ?_)
    (fun s _ h => (k.spread_integrable J h).integral_prod_left) ?_
  · have : IsFiniteMeasure (volume.restrict s) := by
      constructor
      simpa using h
    exact ((Lp.memLp (k.source J)).restrict s).integrable (by norm_num)
  intro s hs p
  rw [integral_integral_swap (k.spread_integrable J p)]
  apply ext_inner_left ℂ
  intro v
  rw [← L2.inner_indicatorConstLp_eq_inner_setIntegral ℂ hs p.ne,source,
    ← integral_inner (k.shift_integrable J),
    ← integral_inner (show Integrable (fun y => ∫ x in s, k.f (x-y) • J y) volume from
      (k.spread_integrable J p).integral_prod_right)]
  apply integral_congr_ae
  filter_upwards with y
  rw [L2.inner_indicatorConstLp_eq_inner_setIntegral]
  congr 1
  exact integral_congr_ae (ae_restrict_of_ae (k.shift_ae y (J y)))

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
