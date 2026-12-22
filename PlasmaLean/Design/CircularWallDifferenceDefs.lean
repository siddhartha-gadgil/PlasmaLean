/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallKernel

/-! # Moving coordinates of a translated difference and its Taylor remainder -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory



def deltaFrame (X Y : ℂ → Angles) (z : ℂ) :=
  components (deriv X z) 1 (Y z-X z)

def deltaForce (P : Angles → Angles) (X Y : ℂ → Angles) (Ω : ℝ) (z : ℂ) :=
  components (deriv X (z+Ω)) 1 (P (Y z)-(P (X z)+jac P X z (Y z-X z)))

end PlasmaLean.Circular.Construction.Flow.RotationSeries
