/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitThermal

/-! # Smooth radial witnesses of a first exit, including tangency to the boundary -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
namespace Crossing
variable {U : Space} {ρ t l a b : ℝ} {n : ℕ}

/-- The transition as a function of squared distance from the centre. -/
def gate (ρ : ℝ) (n : ℕ) (s : ℝ) := Real.smoothTransition (1 + n * (s-ρ^2))

theorem gate_smooth (ρ : ℝ) (n : ℕ) : ContDiff ℝ 1 (gate ρ n) := by
  have e : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff (n:=1)
  exact e.comp (by fun_prop : ContDiff ℝ 1 (fun s : ℝ => 1 + n * (s-ρ^2)))

theorem gate_one (h : ρ^2 ≤ t) : gate ρ n t = 1 :=
  Real.smoothTransition.one_of_one_le (le_add_of_nonneg_right
    (mul_nonneg (by positivity) (sub_nonneg.mpr h)))

theorem gate_zero (h : t < ρ^2) : ∀ᶠ n : ℕ in atTop, gate ρ n t = 0 := by
  have u := sub_pos.mpr h
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (1/(ρ^2-t)))] with n i
  exact Real.smoothTransition.zero_of_nonpos (by linarith only [(div_le_iff₀ u).mp i])

theorem gate_mono (ρ : ℝ) (n : ℕ) : Monotone (gate ρ n) :=
  fun _ _ j => Real.smoothTransition.monotone
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub j le_rfl) (by positivity)))

def slope (ρ : ℝ) (n : ℕ) (r : ℝ) := 2 * deriv (gate ρ n) (r^2)

theorem slope_nonneg (ρ : ℝ) (n : ℕ) (r : ℝ) : 0 ≤ slope ρ n r :=
  mul_nonneg (by norm_num) (gate_mono ρ n).deriv_nonneg

theorem slope_zero (p : 0 ≤ ρ) (h : ρ ≤ t) : slope ρ n t = 0 := by
  have e : IsLocalMax (gate ρ n) (t^2) := by
    apply Eventually.of_forall
    intro s
    change gate ρ n s ≤ _
    rw [gate_one (pow_le_pow_left₀ p h 2)]
    exact Real.smoothTransition.le_one _
  rw [slope,e.deriv_eq_zero,mul_zero]

theorem slope_cont (ρ : ℝ) (n : ℕ) : Continuous (slope ρ n) :=
  continuous_const.mul (((gate_smooth ρ n).continuous_deriv le_rfl).comp (continuous_id.pow 2))

theorem gate_derivative (ρ : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun r => gate ρ n (r^2)) (slope ρ n t * t) t := by
  have e := (gate_smooth ρ n).differentiable one_ne_zero
  convert (e (t^2)).hasDerivAt.comp t ((hasDerivAt_id t).pow 2) using 1
  all_goals simp [slope,Function.comp_def]
  ring

end Crossing

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
