/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingNoRise

/-! # Smooth exponential tensors testing the relativistic speed constraint -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}

/-- Affine scores that decrease along the forward light cone. -/
def tilt (v : Space) (z : State) := ⟪v,z.2.1⟫ - (‖v‖ * SI.light + 1) * z.1

/-- Temporal factor of the exponential score. -/
def decay (ρ : ℝ) (v : Space) (t : ℝ) := Real.exp ((-ρ * (‖v‖ * SI.light + 1)) * t)

/-- Spatial factor of the exponential score. -/
def growth (ρ : ℝ) (v x : Space) := Real.exp (ρ * ⟪v,x⟫)

/-- The growth factor differentiates in the streaming direction. -/
theorem growth_deriv (ρ : ℝ) (v x u : Space) :
    fderiv ℝ (growth ρ v) x u = growth ρ v x * (ρ * ⟪v,u⟫) := by
  let A : Space →L[ℝ] ℝ := ρ • innerSL ℝ v
  have h : HasFDerivAt (growth ρ v) (growth ρ v x • A) x :=
    A.hasFDerivAt.exp
  rw [h.fderiv]
  rfl

/-- The temporal and spatial factors together encode the affine score. -/
theorem tilt_value (y : SI.System W) (i : Fin 4) (ρ : ℝ) (v : Space) (z : State) :
    (tensor y i (decay ρ v) (growth ρ v) 1).1 z = Real.exp (ρ * tilt v z) := by
  simp only [tensor,pairRead,Pi.one_apply,mul_one,decay,growth,← Real.exp_add,tilt]
  congr 1
  ring

/-- Momentum-independent observables see the streaming velocity alone. -/
theorem streaming (y : SI.System W) (i : Fin 4) (φ : Space → ℝ) (t : ℝ) (z : PairSpace) :
    generator y i φ 1 t z = fderiv ℝ φ z.1 (SI.speed i z.2) := by
  have k (p : Space) : Bath.AngleTest.lap (1 : Space → ℝ) p = 0 := by
    simp [Bath.AngleTest.lap,Bath.AngleTest.curve,Function.comp_def]
  simp [generator,y.scattering,y.velocity,k]

/-- Speed at most light makes the tilted generator negative, with a gap
that persists uniformly in position and momentum. -/
theorem tilt_rate (y : SI.System W) (i : Fin 4) {ρ : ℝ} (a : 1 ≤ ρ)
    (v : Space) (z : State) :
    (tensor y i (decay ρ v) (growth ρ v) 1).2.1 z ≤
      -(tensor y i (decay ρ v) (growth ρ v) 1).1 z := by
  have d : deriv (decay ρ v) z.1 = decay ρ v z.1 * ((-ρ * (‖v‖ * SI.light + 1)) * 1) :=
    ((hasDerivAt_id' z.1).const_mul _).exp.deriv
  have h : ⟪v,SI.speed i z.2.2⟫ ≤ ‖v‖ * SI.light :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (SI.speed_le _ _) (norm_nonneg _)))
  have b : -ρ * (‖v‖ * SI.light + 1) + ρ * ⟪v,SI.speed i z.2.2⟫ ≤ -1 := by
    linarith only [a,mul_le_mul_of_nonneg_left h (zero_le_one.trans a)]
  have c : 0 ≤ decay ρ v z.1 * growth ρ v z.2.1 :=
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  simp only [tensor,pairRead,Pi.one_apply,mul_one,d,streaming,growth_deriv]
  linarith only [mul_le_mul_of_nonneg_right b c]

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
