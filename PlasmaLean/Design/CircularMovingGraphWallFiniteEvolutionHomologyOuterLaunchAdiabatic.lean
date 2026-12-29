/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFunctional

/-! # The nonlinear adiabatic boundary equation -/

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

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

namespace Adiabatic

variable {β γ p x y : ℝ} {U : Space}



/-- Total pressure for transported tangential flux U and inverse Jacobian x. -/
def pressure (β γ : ℝ) (U : Space) (x : ℝ) :=
  ‖U‖^2 / 2 * x^2 + β * x^γ

theorem formula (β γ : ℝ) (U : Space) (x : ℝ) :
    pressure β γ U x = ‖x • U‖^2 / 2 + β * x^γ := by
  rw [pressure,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

theorem strict (b : 0 < β) (g : 0 < γ) (U : Space) :
    StrictMonoOn (pressure β γ U) (Ici 0) := by
  intro x hx y _ e
  have d : 0 ≤ x := hx
  exact add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ d e.le 2) (by positivity))
    (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow d e g) b)

theorem exists_positive (b : 0 < β) (g : 0 < γ) (u : 0 < p) (U : Space) :
    ∃ x > (0:ℝ), pressure β γ U x = p := by
  let y := (p / β) ^ γ⁻¹
  have py : 0 < y := by unfold y; positivity
  have c : Continuous (pressure β γ U) :=
    (continuous_const.mul (continuous_id.pow 2)).add
      (continuous_const.mul (Real.continuous_rpow_const g.le))
  have h : y ^ γ = p / β := by
    rw [show y = (p/β) ^ γ⁻¹ from rfl,← Real.rpow_mul (by positivity),inv_mul_cancel₀ g.ne',
      Real.rpow_one]
  have a : pressure β γ U 0 = 0 := by simp [pressure,Real.zero_rpow g.ne']
  have j : p ≤ pressure β γ U y := by
    rw [pressure,h,mul_div_cancel₀ _ b.ne']
    exact le_add_of_nonneg_left (by positivity)
  obtain ⟨x,hx,eq⟩ := intermediate_value_Icc py.le c.continuousOn
    (show p ∈ Icc (pressure β γ U 0) (pressure β γ U y) from ⟨a.le.trans u.le,j⟩)
  exact ⟨x,hx.1.lt_of_ne (fun w => u.ne (a.symm.trans ((congrArg (pressure β γ U) w).trans eq))),eq⟩

def root (β γ : ℝ) (z : Space × ℝ) :=
  Classical.epsilon fun x => 0 < x ∧ pressure β γ z.1 x = z.2

theorem solve (b : 0 < β) (g : 0 < γ) {z : Space × ℝ} (p : 0 < z.2) :
    0 < root β γ z ∧ pressure β γ z.1 (root β γ z) = z.2 :=
  Classical.epsilon_spec (exists_positive b g p z.1)

theorem unique (b : 0 < β) (g : 0 < γ) {z : Space × ℝ} (u : 0 < x)
    (e : pressure β γ z.1 x = z.2) : root β γ z = x := by
  have p : 0 < z.2 := e ▸ (by unfold pressure; positivity : 0 < pressure β γ z.1 x)
  exact (strict b g z.1).injOn (show root β γ z ∈ Ici 0 from (solve b g p).1.le)
    (show x ∈ Ici 0 from u.le) ((solve b g p).2.trans e.symm)

theorem initial (b : 0 < β) (g : 0 < γ) (U : Space) :
    root β γ (U,‖U‖^2 / 2 + β) = 1 :=
  unique b g zero_lt_one (by simp [pressure])

end Adiabatic

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
