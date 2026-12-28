/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEulerHeat

/-! # Hellinger control by relative adiabatic energy for all exponents greater than one -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear


namespace Euler
variable {p γ ρ : ℝ}

private theorem split_power (r : 0 ≤ ρ) (g : 1 < γ) :
    √ρ * (√ρ)^(2*γ-1) = ρ^γ := by
  have e : (1:ℝ)+(2*γ-1) = 2*γ := by ring
  have nz : (1:ℝ)+(2*γ-1) ≠ 0 := by linarith
  conv_lhs => lhs; rw [← Real.rpow_one (√ρ)]
  rw [← Real.rpow_add' (Real.sqrt_nonneg _) nz,e,Real.rpow_mul (Real.sqrt_nonneg _),
    Real.rpow_two,Real.sq_sqrt r]

/-- The coefficient is independent of the adiabatic exponent. At zero
density the bound is exact. -/
theorem heat_hellinger (pp : 0 ≤ p) (g : 1 < γ) (r : 0 ≤ ρ) :
    2*p*(√ρ-1)^2 ≤ heat p γ 1 ρ := by
  have y := Real.sqrt_nonneg ρ
  have b := one_add_mul_self_le_rpow_one_add (show -1 ≤ √ρ-1 by linarith)
    (show 1 ≤ 2*γ-1 by linarith)
  rw [add_sub_cancel] at b
  have t := mul_le_mul_of_nonneg_left b y
  rw [split_power r g] at t
  have k : (γ-1)*(√ρ-1)^2 ≤ ρ^γ - 1 - γ*(ρ-1) := by
    nlinarith only [t,Real.sq_sqrt r,congrArg (γ * ·) (Real.sq_sqrt r)]
  have pos := sub_pos.mpr g
  simp only [heat,div_one,one_mul]
  rw [div_mul_eq_mul_div,le_div_iff₀ pos]
  exact (show _ = 2*p*((γ-1)*(√ρ-1)^2) by ring).le.trans
    (mul_le_mul_of_nonneg_left k (by positivity))

theorem heat_zero_iff (pp : 0 < p) (g : 1 < γ) (r : 0 ≤ ρ) :
    heat p γ 1 ρ = 0 ↔ ρ = 1 := by
  refine ⟨fun z => ?_,fun h => by simp [h,heat]⟩
  have h := (heat_hellinger pp.le g r).trans_eq z
  have a : (√ρ-1)^2 ≤ 0 := nonpos_of_mul_nonpos_right h (by positivity : 0 < 2*p)
  have e := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm a (sq_nonneg _)))
  simpa [e] using (Real.sq_sqrt r).symm

end Euler

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
