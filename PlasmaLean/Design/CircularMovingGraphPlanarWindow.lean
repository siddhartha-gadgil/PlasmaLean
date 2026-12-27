/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphPlanarDuhamel

/-! # Compactly supported spacetime tests and weak propagation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Planar
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric
namespace Line

variable {T : ℝ} {φ a b : ℝ → ℝ → ℝ}

def Window (T : ℝ) (φ : ℝ → ℝ → ℝ) :=
  ∃ R : ℝ, ∀ s ∈ Icc 0 T, ∀ x : ℝ, R < |x| → φ s x = 0

theorem slab_interior (T : ℝ) : ∀ᵐ z ∂slab T, z.1 ∈ Ioo 0 T := by
  have h : ∀ᵐ t ∂volume.restrict (Ioc 0 T), t ∈ Ioo 0 T := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ae_restrict_mem measurableSet_Ioo
  exact Measure.quasiMeasurePreserving_fst.ae h

theorem slab_integrable {f : ℝ × ℝ → ℝ} (h : Continuous f)
    {R : ℝ} (k : ∀ s ∈ Ioo 0 T, ∀ x : ℝ, R < |x| → f (s,x) = 0) :
    Integrable f (slab T) := by
  have l : IsLocallyFiniteMeasure (slab T) := by unfold slab; infer_instance
  let K := (Icc 0 T) ×ˢ closedBall (0:ℝ) R
  have cp : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  apply ((h.continuousOn.integrableOn_compact cp).integrable_indicator cp.measurableSet).congr
  filter_upwards [slab_interior T] with z hz
  by_cases a : z.2 ∈ closedBall (0:ℝ) R
  · exact indicator_of_mem (show z ∈ K from ⟨Ioo_subset_Icc_self hz,a⟩) _
  rw [indicator_of_notMem (show z ∉ K from fun t => a t.2)]
  exact (k _ hz _ (by simpa [mem_closedBall] using a)).symm

theorem Window.integrable (k : Window T φ) (c : Continuous (Function.uncurry φ)) :
    Integrable (Function.uncurry φ) (slab T) := by
  obtain ⟨R,d⟩ := k
  exact slab_integrable c (R:=R) fun s hs x => d s (Ioo_subset_Icc_self hs) x

theorem Window.initial (p : 0 ≤ T) (k : Window T φ) (c : Continuous (Function.uncurry φ)) :
    Integrable (φ 0) := by
  obtain ⟨R,d⟩ := k
  have e : Continuous (φ 0) := c.comp (continuous_const.prodMk continuous_id)
  apply e.integrable_of_hasCompactSupport
  exact HasCompactSupport.intro (isCompact_closedBall 0 R)
    (fun x h => d 0 ⟨le_rfl,p⟩ x (by simpa [mem_closedBall] using h))

theorem Partials.integrable (h : Partials φ a b) (k : Window T φ) :
    Integrable (Function.uncurry a) (slab T) ∧ Integrable (Function.uncurry b) (slab T) := by
  obtain ⟨R,d⟩ := k
  constructor
  · apply slab_integrable h.ca (R:=R)
    intro s hs x hx
    have e : (fun r => φ r x) =ᶠ[𝓝 s] (fun _ => 0) := by
      filter_upwards [Icc_mem_nhds hs.1 hs.2] with r hr using d _ hr _ hx
    exact (h.deriv s x).1.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq e)
  apply slab_integrable h.cb (R:=R)
  intro s hs x hx
  have e : φ s =ᶠ[𝓝 x] (fun _ => 0) := by
    have y : ∀ᶠ t in 𝓝 x, R < |t| := (isOpen_lt continuous_const continuous_id.abs).mem_nhds hx
    exact y.mono fun _ hy => d s (Ioo_subset_Icc_self hs) _ hy
  exact (h.deriv s x).2.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq e)

theorem Partials.constant {σ : ℝ} (h : Partials φ a b)
    (w : ∀ s x, a s x + σ*b s x = 0) (x u v : ℝ) :
    φ u (x+σ*u) = φ v (x+σ*v) := by
  exact is_const_of_deriv_eq_zero (fun t => (h.path σ x t).differentiableAt)
    (fun t => (h.path σ x t).deriv.trans (w _ _)) u v

theorem partials_of_test (h : ContDiff ℝ 1 (Function.uncurry φ)) :
    Partials φ (fun s x => deriv (fun r => φ r x) s) (fun s x => deriv (φ s) x) := by
  have g (s x : ℝ) := (h.differentiable one_ne_zero (s,x)).hasFDerivAt
  have a (s x : ℝ) : HasDerivAt (fun r => φ r x)
      (fderiv ℝ (Function.uncurry φ) (s,x) (1,0)) s := by
    have t := (g s x).comp_hasDerivAt s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))
    exact t
  have b (s x : ℝ) : HasDerivAt (φ s)
      (fderiv ℝ (Function.uncurry φ) (s,x) (0,1)) x := by
    have t := (g s x).comp_hasDerivAt x ((hasDerivAt_const x s).prodMk (hasDerivAt_id' x))
    exact t
  refine ⟨fun s x => ⟨(a s x).differentiableAt.hasDerivAt,
    (b s x).differentiableAt.hasDerivAt⟩,?_,?_⟩
  · simp only [(a _ _).deriv]
    exact (h.continuous_fderiv one_ne_zero).clm_apply continuous_const
  simp only [(b _ _).deriv]
  exact (h.continuous_fderiv one_ne_zero).clm_apply continuous_const

end Line
end PlasmaLean.Circular.Construction.Flow.Persist.Planar
