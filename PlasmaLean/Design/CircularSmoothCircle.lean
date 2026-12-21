/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSmoothScalar
public import PlasmaLean.Design.CircularSmoothGraph
public import PlasmaLean.Design.CircularSmoothResidual

/-! # Analytic invariant circles from the finite graph and preserved density -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

variable {τ s r : ℝ} {E : Plane → Plane} {g : InvariantGraph τ s r E}
  {P : Angles → Angles} {q : Angles → ℂ}

theorem Extension.approximation (h : Extension g P q) (input : CircleInput τ s r E)
    (δ : ℝ) (pd : 0 < δ) : Approximation g P δ :=
  h.approx input (graph_fit scalar_fit g) δ pd

theorem analytic_circle (input : CircleInput τ s r E)
    (D : PreservedDensity (twistStep τ s E)) : AnalyticCircle τ s r E := by
  obtain ⟨j⟩ := input.graph
  obtain ⟨A,b,h⟩ := extension_exists j input D
  obtain ⟨δ,pd,go⟩ := h.threshold input
  exact go (h.approximation input δ pd)

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
