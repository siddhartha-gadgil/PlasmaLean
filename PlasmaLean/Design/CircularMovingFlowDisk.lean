/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFlowSection

/-! # Uniform complex disks of real section maps -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric PlasmaLean.Circular.Construction.Flow.Cauchy

def HolDisk (T : Plane → Plane) (x : Plane) (r M : ℝ) :=
  ∃ G : Angles → Angles, AnalyticOnNhd ℂ G (ball (embedPoint x) r) ∧
    (∀ z ∈ ball (embedPoint x) r, ‖G z - embedPoint (T x)‖ ≤ M) ∧
    ∀ y ∈ ball x r, G (embedPoint y) = embedPoint (T y)

def HolScalar (ρ : Plane → ℝ) (x : Plane) (r M : ℝ) :=
  ∃ G : Angles → ℂ, AnalyticOnNhd ℂ G (ball (embedPoint x) r) ∧
    (∀ z ∈ ball (embedPoint x) r, ‖G z‖ ≤ M) ∧
    ∀ y ∈ ball x r, G (embedPoint y) = (ρ y : ℂ)

end Persist
end PlasmaLean.Circular.Construction.Flow
