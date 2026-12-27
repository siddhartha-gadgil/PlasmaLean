/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMultiplierRotation

/-! # Splitting the time derivative and the two transports -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

namespace Multiplier

open Absorption
open Change.Harmonic

variable {F : ℝ → Y → ℝ} {W : ℝ → Y × Y → ℝ}

theorem stream (c : ContDiff ℝ ∞ (Function.uncurry W))
    (t : ℝ) (x w : Y × Y) :
    timePart W t x + fderiv ℝ (W t) x w =
      fderiv ℝ (Function.uncurry W) (t,x) (1,w) := by
  rw [partial_apply c,spatial_apply c,ContinuousLinearMap.comp_apply,← map_add]
  simp

theorem pair_stream (c : ContDiff ℝ ∞ (Function.uncurry F))
    (η t : ℝ) (x w : Y × Y) :
    timePart (pair η F) t x + fderiv ℝ (pair η F t) x w =
      fderiv ℝ (rectangle η η) (x.2-x.1) (w.2-w.1) * F t x.1 +
      rectangle η η (x.2-x.1) * fderiv ℝ (Function.uncurry F) (t,x.1) (1,w.1) := by
  rw [stream (pair_smooth _ c)]
  have k := (((rectangle_smooth η η).differentiable (by simp)) (x.2-x.1)).hasFDerivAt.comp
    (t,x) (((hasFDerivAt_snd (𝕜:=ℝ)).sub hasFDerivAt_fst).comp (t,x) hasFDerivAt_snd)
  have b := hasFDerivAt_snd (𝕜:=ℝ) (p:=(t,x))
  have l := (hasFDerivAt_fst (𝕜:=ℝ) (p:=x)).comp (t,x) b
  have n := (hasFDerivAt_fst (𝕜:=ℝ) (p:=(t,x))).prodMk l
  have j := (c.differentiable (by simp) (t,x.1)).hasFDerivAt.comp (t,x) n
  erw [(k.mul j).fderiv]
  simp [Function.uncurry,add_comm,mul_comm]

end Multiplier

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
