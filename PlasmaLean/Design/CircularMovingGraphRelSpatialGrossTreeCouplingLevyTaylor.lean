/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLevySmall

/-! # Capped cubic remainder for the complex exponential -/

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

namespace Stochastic

variable {Ω Z : Type} {mΩ : MeasurableSpace Ω} {mZ : MeasurableSpace Z}
    {ℱ : Filtration I mΩ} {μ : Measure Ω} {v w s t : I}
    {X Y U V : I → Ω → ℝ} {f h : Ω → ℝ} {g k : Z → ℝ}
variable {ρ : TimeLaw μ Z} {E : Set Ω}
namespace Levy

variable {c : ℝ} {n j : ℕ} {a b : I}

def osc (x : ℝ) := Complex.exp ((x:ℂ) * Complex.I)
def quadratic (x : ℝ) := 1 + (x:ℂ) * Complex.I - (x:ℂ)^2/2
def err (x : ℝ) := osc x - quadratic x

@[simp] theorem osc_norm (x : ℝ) : ‖osc x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem osc_add (x y : ℝ) : osc (x+y) = osc x * osc y := by
  simp [osc,add_mul,Complex.exp_add]

theorem err_small (x : ℝ) (h : ‖x‖ ≤ 1) : ‖err x‖ ≤ 4 * ‖x‖ * x^2 := by
  have m : ‖(x:ℂ)*Complex.I‖ ≤ 1 := by simpa [norm_mul] using h
  have a : (∑ j ∈ Finset.range 3, ((x:ℂ)*Complex.I)^j / ↑j.factorial) = quadratic x := by
    norm_num [Finset.sum_range_succ,Nat.factorial,mul_pow,Complex.I_sq,quadratic]
    ring
  have b := Complex.exp_bound m (n:=3) (by norm_num)
  rw [a] at b
  refine b.trans ?_
  norm_num [Nat.factorial,norm_mul]
  rw [show |x|^3 = |x| * x^2 by rw [←sq_abs x];ring]
  nlinarith [mul_nonneg (abs_nonneg x) (sq_nonneg x)]

theorem err_large (x : ℝ) (h : 1 ≤ ‖x‖) : ‖err x‖ ≤ 4 * 1 * x^2 := by
  have b := (norm_sub_le (osc x) (quadratic x)).trans
    (add_le_add le_rfl ((norm_sub_le _ _).trans
      (add_le_add (norm_add_le (1:ℂ) ((x:ℂ) * Complex.I)) le_rfl)))
  refine b.trans ?_
  norm_num [norm_div,norm_mul,norm_pow,Real.norm_eq_abs,sq_abs]
  rw [Real.norm_eq_abs] at h
  nlinarith [sq_nonneg (|x|-1),sq_abs x]

theorem err_estimate (x : ℝ) : ‖err x‖ ≤ 4 * min 1 ‖x‖ * x^2 := by
  rcases le_total ‖x‖ 1 with h|h
  · rw [min_eq_right h]
    exact err_small x h
  rw [min_eq_left h]
  exact err_large x h

end Levy

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
