/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelIsotropicLinear

/-! # Continuous time coefficients and differentiability in momentum -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval


open scoped ENNReal
namespace Isotropic
open Pulse.Exterior RelBackground Column Pulse.Discrepancy.Exterior


/-- Only momentum derivatives are required for the source. The sensor and
gate coefficients are allowed to be merely continuous in time. -/
structure Regular (F : ℝ → Space → ℝ) : Prop where
  joint : Continuous (Function.uncurry F)
  diff : ∀ t, Differentiable ℝ (F t)
  grad : Continuous (fun z : ℝ × Space => fderiv ℝ (F z.1) z.2)

namespace Regular

variable {A B : ℝ → Space → ℝ}

theorem of_smooth (h : ContDiff ℝ 1 (Function.uncurry A)) : Regular A := by
  let D := ContinuousLinearMap.inr ℝ ℝ Space
  have d (t : ℝ) (x : Space) : HasFDerivAt (A t)
      ((fderiv ℝ (Function.uncurry A) (t,x)).comp D) x :=
    ((h.differentiable one_ne_zero (t,x)).hasFDerivAt).comp x
      (hasFDerivAt_prodMk_right t x)
  refine ⟨h.continuous, fun t x => (d t x).differentiableAt, ?_⟩
  simp only [(d _ _).fderiv]
  exact (h.continuous_fderiv one_ne_zero).clm_comp continuous_const

theorem time {g : ℝ → ℝ} (h : Continuous g) : Regular (fun t _ => g t) := by
  refine ⟨h.comp continuous_fst,fun _ => differentiable_const _,?_⟩
  simp only [fderiv_fun_const]
  exact continuous_const

theorem space {g : Space → ℝ} (h : ContDiff ℝ 1 g) : Regular (fun _ x => g x) :=
  of_smooth (h.comp contDiff_snd)

theorem zero : Regular (fun _ _ => 0) := time continuous_const

theorem add (a : Regular A) (b : Regular B) : Regular (fun t x => A t x + B t x) := by
  refine ⟨a.joint.add b.joint,fun t => (a.diff t).add (b.diff t),?_⟩
  simp only [fderiv_fun_add (a.diff _ _) (b.diff _ _)]
  exact a.grad.add b.grad

theorem mul (a : Regular A) (b : Regular B) : Regular (fun t x => A t x * B t x) := by
  refine ⟨a.joint.mul b.joint,fun t => (a.diff t).mul (b.diff t),?_⟩
  simp only [fderiv_fun_mul (a.diff _ _) (b.diff _ _)]
  exact (a.joint.smul b.grad).add (b.joint.smul a.grad)

theorem evaluate (a : Regular A) (x : Space) : Continuous (fun t => A t x) :=
  a.joint.comp (continuous_id.prodMk continuous_const)

end Regular

def prim (F : ℝ → Space → ℝ) (t : ℝ) (x : Space) := ∫ s in (0:ℝ)..t, F s x

theorem Regular.smooth {A : ℝ → Space → ℝ} (h : Regular A) :
    ContDiff ℝ 1 (Function.uncurry (prim A)) :=
  cumulative_smooth (F:=fun x t => A t x) (h.joint.comp continuous_swap) h.diff
    (h.grad.comp continuous_swap)

theorem Regular.slope {A : ℝ → Space → ℝ} (h : Regular A) (t : ℝ) (x : Space) :
    HasDerivAt (fun s => prim A s x) (A t x) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((h.evaluate x).intervalIntegrable (μ:=volume) 0 t)
    ((h.evaluate x).stronglyMeasurableAtFilter _ _) (h.evaluate x).continuousAt

end Isotropic
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
