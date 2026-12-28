/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridMaximum

/-! # Integrable control of fourth-order kinetic variations -/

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

open ProbabilityTheory
open scoped ProbabilityTheory

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {τ : ℕ → ℝ} {H : Measure (ℕ → State)} {K L : ℕ → Kernel State State}
    {n m : ℕ} {u : Transition.Jet State}
variable {F : Finset Stamp} {a b c : Stamp} {P : Measure Book} {Q : Measure Marked}
variable {x z : State} {C : ℝ}

/-- Eliminate the angular bracket in favour of the measured generators
of the test and its square. This uses only integrable generator terms. -/
theorem fourth_formula (y : SI.System W) (i : Fin 4) (u : Transition.Jet State) (x z : State) :
    fourthRate y i u x z = (u.1 z - u.1 x)^2 *
      (6 * (Transition.Jet.product (frequency y i) u u).2.1 z -
        (8 * u.1 z + 4 * u.1 x) * u.2.1 z) := by
  unfold fourthRate Transition.Jet.product
  dsimp
  ring

/-- Uniform bound valid for any choice of the earlier phase. -/
theorem fourth_bound (y : SI.System W) (i : Fin 4)
    (a : ‖u.1 x‖ ≤ C) (b : ‖u.1 z‖ ≤ C) :
    ‖fourthRate y i u x z‖ ≤ (C + C)^2 *
      (6 * ‖(Transition.Jet.product (frequency y i) u u).2.1 z‖ +
        (8 * C + 4 * C) * ‖u.2.1 z‖) := by
  rw [fourth_formula,norm_mul,norm_pow]
  apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sub_le _ _).trans (add_le_add b a)) _) _ (norm_nonneg _) (sq_nonneg _)
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul]
  norm_num
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  rw [Real.norm_eq_abs] at a b
  norm_num
  exact add_le_add (mul_le_mul_of_nonneg_left b (by norm_num))
    (mul_le_mul_of_nonneg_left a (by norm_num))

/-- Measurability of the fourth-order variation rate despite the
possibly discontinuous physical coefficients. -/
theorem fourth_meas (y : SI.System W) (i : Fin 4) (f : Continuous u.1)
    (g : Measurable u.2.1)
    (h : Measurable (Transition.Jet.product (frequency y i) u u).2.1) :
    Measurable (Function.uncurry (fourthRate y i u)) := by
  unfold Function.uncurry
  simp only [fourth_formula]
  fun_prop

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
