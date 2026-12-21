/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWireKernel
public import PlasmaLean.Design.CircularCoilSource

/-! # A finite-width current obtained by radial regularization -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval

def wireField (f : ℝ → ℝ) (μ b : ℝ) (γ : ℝ → Space) (x : Space) :=
  (μ*b/(4*π)) • ∫ t in (0:ℝ)..2*π, cross (deriv γ t) (wireKernel f (x - γ t))

def wireWeight (f : ℝ → ℝ) (s : ℝ) := 3*f s + 2*s*deriv f s

def wireCurrent (f : ℝ → ℝ) (b : ℝ) (γ : ℝ → Space) (x : Space) :=
  (b/(4*π)) • ∫ t in (0:ℝ)..2*π, wireWeight f (‖x - γ t‖^2) • deriv γ t

end PlasmaLean.Circular.CoilControl
