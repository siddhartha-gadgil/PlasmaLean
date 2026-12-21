/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapDefs

/-! # Characters and complex angular strips -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

abbrev Mode := ℤ × ℤ
abbrev Angles := ℂ × ℂ

def lengthK (k : Mode) : ℝ := |(k.1:ℝ)| + |(k.2:ℝ)|

def strip (s : ℝ) := {z : Angles | |z.1.im| < s ∧ |z.2.im| < s}

theorem strip_open (s : ℝ) : IsOpen (strip s) :=
  (isOpen_lt (by fun_prop : Continuous (fun z : Angles => |z.1.im|)) continuous_const).inter
    (isOpen_lt (by fun_prop : Continuous (fun z : Angles => |z.2.im|)) continuous_const)

def phaseK (k : Mode) : Angles →L[ℂ] ℂ :=
  Complex.I • ((k.1:ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ +
    (k.2:ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ)

theorem phaseK_apply (k : Mode) (z : Angles) :
    phaseK k z = Complex.I * ((k.1:ℂ)*z.1+(k.2:ℂ)*z.2) := rfl

def wave (k : Mode) (z : Angles) := Complex.exp (phaseK k z)

end PlasmaLean.Circular.CoilControl.Newton
