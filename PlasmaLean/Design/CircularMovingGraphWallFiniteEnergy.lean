/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallVariation

/-! # Exact finite ideal energy in a common moving chart -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

variable {B V U : Space → Space} {x : Space} {D : Set Space}
variable {p γ h K : ℝ}

/-- The thermal energy above its affine support plane, in units of
twice the permeability times physical energy. Here `n` is the mass per
reference volume in units of the initial density. -/
def heat (p γ J n : ℝ) :=
  2 * p / (γ-1) * (J * (n/J)^γ - J - γ * (n-J))

theorem heat_nonneg (pp : 0 ≤ p) (pg : 1 < γ) {J n : ℝ} (pj : 0 < J) (pn : 0 ≤ n) :
    0 ≤ heat p γ J n := by
  have u := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ n/J-1 by linarith [div_nonneg pn pj.le]) pg.le
  rw [add_sub_cancel] at u
  have a := mul_le_mul_of_nonneg_left u pj.le
  have b := mul_div_cancel₀ n pj.ne'
  unfold heat
  apply mul_nonneg (by have := sub_pos.mpr pg; positivity)
  linarith only [a,congrArg (γ * ·) b]

/-- Magnetic flux and mass are specified after pullback. The flux is
`B+U`, with no bound on the size of the additional field `U`. -/
def stored (V B U : Space → Space) (n : Space → ℝ) (p γ : ℝ) (x : Space) :=
  let J := pathJac V 1 x
  let Y := B x + U x
  ‖Y + fderiv ℝ V x Y‖^2 / J + 2*p/(γ-1) * (J * (n x/J)^γ)

/-- The initial energy uses the unperturbed density and magnetic field. -/
def initial (B : Space → Space) (p γ : ℝ) (x : Space) := ‖B x‖^2 + 2*p/(γ-1)

theorem thermal_identity {J n : ℝ} (pg : 1 < γ) (p : ℝ) :
    2*p/(γ-1) * (J * (n/J)^γ) - 2*p/(γ-1) = heat p γ J n -
      2*p*(J-1) + (2*p*γ/(γ-1))*(n-1) := by
  unfold heat
  have ne := (sub_pos.mpr pg).ne'
  field_simp
  ring

/-- Test the perspective of the squared norm against any vector. -/
theorem tangent (Y Z : Space) {J : ℝ} (j : 0 < J) :
    2*⟪Z,Y⟫ - J*‖Z‖^2 ≤ ‖Y‖^2/J := by
  rw [le_div_iff₀ j]
  have a := sq_nonneg ‖Y-J • Z‖
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_of_nonneg j.le,
    real_inner_comm Z Y] at a
  linarith only [a]

end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
