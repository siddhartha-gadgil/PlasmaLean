/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJumpOpposedConstruction

/-! # Uniformly independent traces at the equal-pressure endpoint -/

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

theorem stack_angle {K B : Map3} {ω b x r β L μ t Q : ℝ}
    (seed : MarkedSeed K B ω b) (tr : WindingTrace K B t x r β)
    (pr : 0 < r) (pl : 0 < L) (eq : L^2*t = μ*(Q-Q)) (ne : x ≠ ω) :
    ∃ c : ℝ, 0 < c ∧ ∀ z, ∀ l : ℝ, c ≤ ‖tr.X z - l • B z‖ := by
  rw [sub_self,mul_zero] at eq
  have e := (mul_eq_zero.mp eq).resolve_left (pow_ne_zero 2 pl.ne')
  subst t
  exact jump_angle seed tr pr (fun _ h => ne (equal_winding seed tr h))

end Persist

end PlasmaLean.Circular.Construction.Flow
