/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallChartInverse

/-! # Compatible period translations at the seams of the vacuum chart -/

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

def MatchedSeams (P : BoxPoint → Space) :=
  ∀ u : BoxPoint → ℝ, Angles u → ∀ p ∈ cutBox 1, ∀ q ∈ cutBox 1, P p = P q →
    ∃ v : BoxPoint, q = p + v ∧ Function.Periodic P v ∧ Function.Periodic u v

end Persist

end PlasmaLean.Circular.Construction.Flow
