/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackPressure
public import Mathlib.Analysis.PSeries

/-! # Frequencies on the retained sets for pressure matching -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval

def gap (a h γ : ℝ) (n j : ℕ) :=
  {x : ℝ | |x-a| ≤ h ∧ ∃ k : ℤ, |(j:ℝ)*x-k| < γ / (j:ℝ)^n}

def retained (γ : ℝ) (n : ℕ) :=
  {x : ℝ | ∀ j : ℕ, 0 < j → ∀ k : ℤ, γ / (j:ℝ)^n ≤ |(j:ℝ)*x-k|}

def discarded (a h γ : ℝ) (n : ℕ) :=
  {x : ℝ | |x-a| ≤ h ∧ x ∉ retained γ n}

end PlasmaLean.Circular.CoilControl
