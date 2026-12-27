/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import PlasmaLean.Design.CircularMovingGraphRelColumnCellPacket

/-! # A jointly differentiable primitive of a time-dependent momentum field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species
open scoped NNReal ENNReal
open Rel.Kernel Rel.Kernel.Local

namespace Column

/-- The accumulated hazard is C¹ in time and momentum. No time derivative
of the instantaneous hazard is required. -/
theorem cumulative_smooth {F : Space → ℝ → ℝ}
    (h : Continuous (Function.uncurry F))
    (d : ∀ t, Differentiable ℝ (fun x => F x t))
    (c : Continuous (fun p : Space × ℝ => fderiv ℝ (fun x => F x p.2) p.1)) :
    ContDiff ℝ 1 (fun p : ℝ × Space => ∫ t in (0:ℝ)..p.1, F p.2 t) := by
  let A (t : ℝ) (x : Space) := ContinuousLinearMap.toSpanSingleton ℝ (F x t)
  let B (t : ℝ) (x : Space) := ∫ s in (0:ℝ)..t, fderiv ℝ (fun y => F y s) x
  have ca : Continuous (Function.uncurry A) :=
    (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.comp (h.comp continuous_swap)
  have cb : Continuous (Function.uncurry B) :=
    (intervalIntegral.continuous_parametric_primitive_of_continuous
      (μ:=volume) (a₀:=0) (f:=fun x t => fderiv ℝ (fun y => F y t) x) c).comp
      continuous_swap
  have ht (x : Space) : Continuous (F x) :=
    h.comp (continuous_const.prodMk continuous_id)
  have dr (p : ℝ × Space) :
      HasFDerivAt (fun z : ℝ × Space => ∫ t in (0:ℝ)..z.1, F z.2 t)
        ((A p.1 p.2).coprod (B p.1 p.2)) p :=
    (hasStrictFDerivAt_uncurry_coprod (𝕜:=ℝ) (u:=p)
      (f:=fun t x => ∫ s in (0:ℝ)..t, F x s) (f₁:=A) (f₂:=B)
      (Eventually.of_forall fun z =>
        (intervalIntegral.integral_hasDerivAt_right ((ht z.2).intervalIntegrable _ _)
          (ht z.2).stronglyMeasurable.stronglyMeasurableAtFilter
          (ht z.2).continuousAt).hasFDerivAt)
      (Eventually.of_forall fun _ =>
        intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (f:=F)
          univ_mem h.continuousOn (fun t _ => (d t).differentiableOn) c.continuousOn)
      ca.continuousAt cb.continuousAt).hasFDerivAt
  refine contDiff_one_iff_fderiv.mpr ⟨fun z => (dr z).differentiableAt, ?_⟩
  rw [funext fun z => (dr z).fderiv]
  exact ca.continuousLinearMapCoprod cb

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
