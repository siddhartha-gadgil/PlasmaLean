/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticDragWindows

/-! # Explicit drag energy and the exact crossing test -/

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
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace Diagnostic

open ReactionLaw PlasmaLean.Contract

namespace Drag

variable {τ c u x y : ℝ}

/-- The finite slowing time law, extended with zero energy after stopping. -/
def energy (τ c x u : ℝ) : ℝ :=
  (max ((speedCube x + speedCube c) * Real.exp (-(3*u/τ)) - speedCube c) 0) ^ (2/3:ℝ)

theorem energy_continuous : Continuous (energy τ c x) := by
  unfold energy
  exact Continuous.rpow_const (by fun_prop) (fun _ => Or.inr (by norm_num))

theorem cube_pow (p : 0 < y) : speedCube y ^ (2/3:ℝ) = y := by
  rw [speedCube,Real.sqrt_eq_rpow,show y * y ^ (1/2:ℝ) = y ^ (1 + 1/2:ℝ) by
    rw [Real.rpow_add p, Real.rpow_one],
    ← Real.rpow_mul p.le,show ((1+1/2)*(2/3):ℝ) = 1 by norm_num,Real.rpow_one]

/-- A strict threshold excludes the instant of downward crossing. -/
theorem above (a : 0 < τ) (p : 0 < c) (q : 0 < x) (r : 0 < y) :
    y < energy τ c x u ↔ u < τ * cross c x y := by
  unfold energy
  have j := positive r
  have h := add_pos j (positive p)
  have k := div_pos (add_pos (positive q) (positive p)) h
  have b : ∀ v : ℝ, y < max v 0 ^ (2/3:ℝ) ↔ speedCube y < v := by
    intro v
    calc
      _ ↔ speedCube y ^ (2/3:ℝ) < max v 0 ^ (2/3:ℝ) := by rw [cube_pow r]
      _ ↔ speedCube y < max v 0 :=
        Real.rpow_lt_rpow_iff j.le (le_max_right _ _) (by norm_num)
      _ ↔ _ := by rw [lt_max_iff,or_iff_left (not_lt.mpr j.le)]
  rw [b,lt_sub_iff_add_lt,Real.exp_neg,lt_mul_inv_iff₀ (Real.exp_pos _),
    mul_comm (speedCube y + speedCube c),← lt_div_iff₀ h,← Real.lt_log_iff_exp_lt k,
    div_lt_iff₀ a,cross]
  constructor <;> intro v <;> linarith only [v]

end Drag

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
