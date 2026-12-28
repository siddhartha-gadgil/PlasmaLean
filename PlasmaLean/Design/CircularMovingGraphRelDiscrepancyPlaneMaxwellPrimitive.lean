/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyPlaneMaxwellEvolution

/-! # Gauss law from a neutral charge continuity equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Plane
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Planar.Line
open scoped RealInnerProductSpace

variable {T D : ℝ} {φ a b : ℝ → ℝ → ℝ}
    {W : ℝ → Space} {J : ℝ × ℝ → Space}

/-- An antiderivative with zero terminal trace. -/
def tail (T : ℝ) (φ : ℝ → ℝ → ℝ) (s x : ℝ) := ∫ u in T..s, φ u x

theorem tail_zero (T : ℝ) (φ : ℝ → ℝ → ℝ) (x : ℝ) : tail T φ T x = 0 := by
  simp [tail]

theorem tail_window (k : Window T φ) : Window T (tail T φ) := by
  obtain ⟨R,d⟩ := k
  refine ⟨R,fun s hs x hx => ?_⟩
  rw [tail,intervalIntegral.integral_of_ge hs.2]
  apply neg_eq_zero.mpr
  exact integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Ioc).mono
    fun y hy => d y ⟨hs.1.trans hy.1.le,hy.2⟩ x hx)

theorem tail_cont (T : ℝ) (h : Continuous (Function.uncurry φ)) :
    Continuous (Function.uncurry (tail T φ)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun y : ℝ × ℝ => fun u => φ u y.2)
    (h.comp (continuous_snd.prodMk continuous_fst.snd)) continuous_fst

theorem tail_partials (T : ℝ) (h : Partials φ a b) :
    Partials (tail T φ) φ (tail T b) := by
  refine ⟨fun s x => ?_,h.cont,tail_cont T h.cb⟩
  have j (y : ℝ) : Continuous (fun u => φ u y) :=
    h.cont.comp (continuous_id.prodMk continuous_const)
  have l : Continuous (fun u => b u x) :=
    h.cb.comp (continuous_id.prodMk continuous_const)
  refine ⟨intervalIntegral.integral_hasDerivAt_right ((j x).intervalIntegrable T s)
    (j x).stronglyMeasurable.stronglyMeasurableAtFilter (j x).continuousAt,?_⟩
  obtain ⟨C,c⟩ := (isCompact_uIcc.prod (isCompact_closedBall x 1)).exists_bound_of_continuousOn
    (s := uIcc T s ×ˢ closedBall x 1) h.cb.continuousOn
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x t => φ t x) (F' := fun x t => b t x) (bound := fun _ => C)
    (closedBall_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun y => (j y).aestronglyMeasurable)
    ((j x).intervalIntegrable T s) l.aestronglyMeasurable
    (ae_of_all _ fun t ht y hy => c (t,y) ⟨uIoc_subset_uIcc ht,hy⟩)
    intervalIntegrable_const (ae_of_all _ fun t _ y _ => (h.deriv t y).2)).2

theorem spatial_window (h : Partials φ a b) (k : Window T φ) : Window T b := by
  obtain ⟨R,d⟩ := k
  refine ⟨R,fun s hs x hx => ?_⟩
  have e : φ s =ᶠ[𝓝 x] fun _ => 0 := by
    have y : ∀ᶠ t in 𝓝 x, R < |t| := (isOpen_lt continuous_const continuous_id.abs).mem_nhds hx
    exact y.mono fun _ hy => d s hs _ hy
  exact (h.deriv s x).2.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq e)


end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Plane
