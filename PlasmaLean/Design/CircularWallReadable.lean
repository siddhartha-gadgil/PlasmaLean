/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallTubeInverse

/-! # An open condition on the first jet for local normal coordinates -/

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

namespace CurvedFace
variable (i : CurvedFace)

abbrev Perturbation := Space × (Plane →L[ℝ] Space)

def readable (a d : ℝ) (q : Plane) (v : Perturbation) : Prop :=
  let y := i.toTestFace.map q + v.1
  let L := fderiv ℝ i.toTestFace.map q + v.2
  ∃ D : Space → BoxPoint, AnalyticAt ℝ D y ∧
    (∀ᶠ x in 𝓝 y, i.tube (D x) = x) ∧
    dist (D y) (0,q) < a ∧ |(D y).1| < d ∧
    ‖(ContinuousLinearMap.fst ℝ ℝ Plane).comp ((fderiv ℝ D y).comp L)‖ < d/2 ∧
    ‖(ContinuousLinearMap.snd ℝ ℝ Plane).comp ((fderiv ℝ D y).comp L) -
      ContinuousLinearMap.id ℝ Plane‖ < 1/2

end CurvedFace

end Persist

end PlasmaLean.Circular.Construction.Flow
