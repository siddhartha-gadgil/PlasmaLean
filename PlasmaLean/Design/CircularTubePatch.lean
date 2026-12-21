/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularShearLocal

/-! # Local estimates for a complex return map and its reciprocal density -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

variable {P : Angles → Angles} {q : Angles → ℂ} {y : Angles} {B : ℝ}

structure Patch (P : Angles → Angles) (q : Angles → ℂ) (y : Angles) (B : ℝ) : Prop where
  dp : DifferentiableAt ℂ P y
  dd : DifferentiableAt ℂ (fderiv ℂ P) y
  dq : DifferentiableAt ℂ q y
  nz : q y ≠ 0
  ret : ‖fderiv ℂ P y‖ ≤ B
  second : ‖fderiv ℂ (fderiv ℂ P) y‖ ≤ B
  den : ‖q y‖ ≤ B
  inv : ‖(q y)⁻¹‖ ≤ B
  grad : ‖fderiv ℂ q y‖ ≤ B
  law : (fderiv ℂ P y).det * q y = q (P y)

theorem Patch.mono (h : Patch P q y B) {C : ℝ} (le : B ≤ C) : Patch P q y C :=
  ⟨h.dp,h.dd,h.dq,h.nz,h.ret.trans le,h.second.trans le,h.den.trans le,h.inv.trans le,
    h.grad.trans le,h.law⟩

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
