/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSlitRoot

/-! # Pointwise controls before choosing a Newton schedule -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open JetData Setup
namespace ComplexMetric

abbrev Point := ℂ × Angles × State5

def cap (n : ℕ) := (n:ℝ)+1

structure Control (f : ComplexMetric) (ω : ℝ) (n : ℕ) (t : ℂ) (z : Angles) (v : State5) : Prop where
  good : f.Good t z (position v)
  jac : v.2.2.1 ≠ 0
  j : ‖v.2.2.1‖ < cap n
  p : ‖momentum v‖ < cap n
  q : ‖f.curvature t z v‖ < cap n
  lower : (cap n)⁻¹ < (f.curvature t z v).re
  E : ‖energy (f.H t z) v‖ < cap n
  R : ‖winding ω (f.V t z) v‖ < cap n

def region (f : ComplexMetric) (ω : ℝ) (n : ℕ) : Set Point :=
  {p | f.Control ω n p.1 p.2.1 p.2.2}

end ComplexMetric

end PlasmaLean.Circular.CoilControl.Newton
