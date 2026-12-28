/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPhotonDark

/-! # The causal grey transfer equation along one characteristic -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Grey


/-- Time integral of the absorption rate along the ray. -/
def depth (a : ℝ → ℝ) (t : ℝ) := ∫ s in (0:ℝ)..t, a s

/-- Energy intensity with a specified launch value, measured along
the characteristic. Time-dependent absorption and emission are
allowed, with neither scattering nor boundary reflection. -/
def along (a j : ℝ → ℝ) (seed t : ℝ) :=
  Real.exp (-(depth a t)) * (seed + depth (fun s => Real.exp (depth a s) * j s) t)

variable {a j : ℝ → ℝ} {seed t : ℝ}

theorem depth_deriv (ha : Continuous a) (t : ℝ) : HasDerivAt (depth a) (a t) t :=
  intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable 0 t)
    ha.stronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt

theorem depth_cont (ha : Continuous a) : Continuous (depth a) :=
  continuous_iff_continuousAt.mpr (fun t => (depth_deriv ha t).continuousAt)

theorem initial (a j : ℝ → ℝ) (seed : ℝ) : along a j seed 0 = seed := by
  simp [along,depth]

theorem equation (ha : Continuous a) (hj : Continuous j) (seed t : ℝ) :
    HasDerivAt (along a j seed) (j t - a t * along a j seed t) t := by
  have g : Continuous (fun y => Real.exp (depth a y) * j y) := (depth_cont ha).rexp.mul hj
  have d := (depth_deriv ha t).neg.exp
  convert d.mul ((depth_deriv g t).const_add seed) using 1
  · rfl
  simp only [along,Pi.neg_apply]
  rw [← mul_assoc (Real.exp (-depth a t)) (Real.exp (depth a t)),← Real.exp_add,neg_add_cancel,
    Real.exp_zero]
  ring

theorem positive (p : 0 < seed) (ht : 0 ≤ t) (b : ∀ s ∈ Icc 0 t, 0 ≤ j s) :
    0 < along a j seed t := by
  apply mul_pos (Real.exp_pos _) (add_pos_of_pos_of_nonneg p _)
  exact intervalIntegral.integral_nonneg ht fun s hs =>
    mul_nonneg (Real.exp_pos _).le (b s hs)

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
