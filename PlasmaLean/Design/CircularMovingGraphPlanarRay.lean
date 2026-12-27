/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphPlanarKinetic
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! # Absolutely continuous Maxwell transport along straight characteristics -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Planar
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric
namespace Line

variable {φ a b : ℝ → ℝ → ℝ} {T : ℝ}

structure Partials (φ a b : ℝ → ℝ → ℝ) : Prop where
  deriv : ∀ s x, HasDerivAt (fun r => φ r x) (a s x) s ∧ HasDerivAt (φ s) (b s x) x
  ca : Continuous (Function.uncurry a)
  cb : Continuous (Function.uncurry b)

theorem Partials.derivative (h : Partials φ a b) (z : ℝ × ℝ) :
    HasFDerivAt (Function.uncurry φ)
      ((ContinuousLinearMap.toSpanSingleton ℝ (a z.1 z.2)).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ (b z.1 z.2))) z :=
  (hasStrictFDerivAt_uncurry_coprod (𝕜:=ℝ) (u:=z) (f:=φ)
    (f₁:=fun t x => ContinuousLinearMap.toSpanSingleton ℝ (a t x))
    (f₂:=fun t x => ContinuousLinearMap.toSpanSingleton ℝ (b t x))
    (Eventually.of_forall fun p => ((h.deriv p.1 p.2).1).hasFDerivAt)
    (Eventually.of_forall fun p => ((h.deriv p.1 p.2).2).hasFDerivAt)
    (((ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.comp h.ca).continuousAt)
    (((ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.comp h.cb).continuousAt)).hasFDerivAt

theorem Partials.cont (h : Partials φ a b) : Continuous (Function.uncurry φ) :=
  continuous_iff_continuousAt.mpr fun z => (h.derivative z).continuousAt

theorem Partials.path (h : Partials φ a b) (σ x t : ℝ) :
    HasDerivAt (fun s => φ s (x+σ*s)) (a t (x+σ*t) + σ*b t (x+σ*t)) t := by
  have k := (hasDerivAt_id' t).prodMk (((hasDerivAt_id' t).const_mul σ).const_add x)
  have l := (h.derivative (t,x+σ*t)).comp_hasDerivAt t k
  simpa [Function.uncurry,Function.comp_def,ContinuousLinearMap.coprod_apply] using l

theorem Partials.path_ac (h : Partials φ a b) (σ x T : ℝ) :
    AbsolutelyContinuousOnInterval (fun s => φ s (x+σ*s)) 0 T := by
  apply ContDiffOn.absolutelyContinuousOnInterval
  apply ContDiff.contDiffOn
  refine contDiff_one_iff_deriv.mpr ⟨fun t => (h.path σ x t).differentiableAt,?_⟩
  have c : Continuous (fun s => (s,x+σ*s)) := by fun_prop
  rw [funext (fun t => (h.path σ x t).deriv)]
  exact (h.ca.comp c).add ((h.cb.comp c).const_mul _)

/-- Along each ray only absolute continuity is needed. The incident value
can therefore be the trace of a bounded step in the launch. -/
theorem energy_ray {j : ℝ → ℝ} (i : IntervalIntegrable j volume 0 T)
    (h : Partials φ a b) (e : ∀ x, φ T x = 0) (σ x u : ℝ) :
    let Y := fun t => u - ∫ s in (0:ℝ)..t, j s
    (∫ t in (0:ℝ)..T, -(Y t ^ 2 * (a t (x+σ*t) + σ*b t (x+σ*t))) +
        2 * Y t * j t * φ t (x+σ*t)) = u^2 * φ 0 x := by
  intro Y
  have c : AbsolutelyContinuousOnInterval (fun _ => u) 0 T :=
    ContDiffOn.absolutelyContinuousOnInterval contDiffOn_const
  have cy : AbsolutelyContinuousOnInterval Y 0 T :=
    c.sub (i.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have z := (cy.fun_mul cy).fun_mul (h.path_ac σ x T)
  have m : (∫ t in (0:ℝ)..T, Y t ^ 2 * (a t (x+σ*t) + σ*b t (x+σ*t)) -
        2 * Y t * j t * φ t (x+σ*t)) =
      Y T * Y T * φ T (x+σ*T) - Y 0 * Y 0 * φ 0 (x+σ*0) := by
    apply z.integral_eq_sub_of_ae_hasDerivAt
    filter_upwards [i.ae_hasDerivAt_integral] with t ht r
    have y : HasDerivAt Y (-j t) t :=
      (ht (uIoc_subset_uIcc r) _ left_mem_uIcc).const_sub u
    convert (y.mul y).mul (h.path σ x t) using 1
    simp only [Pi.mul_apply]
    ring
  simp only [show Y 0 = u by simp [Y],e,mul_zero,add_zero,zero_sub] at m
  rw [show (fun t => -(Y t ^ 2 * (a t (x+σ*t) + σ*b t (x+σ*t))) +
        2 * Y t * j t * φ t (x+σ*t)) = fun t =>
      -(Y t ^ 2 * (a t (x+σ*t) + σ*b t (x+σ*t)) -
        2 * Y t * j t * φ t (x+σ*t)) by funext t; ring,
    intervalIntegral.integral_neg,m,neg_neg,sq]

end Line
end PlasmaLean.Circular.Construction.Flow.Persist.Planar
