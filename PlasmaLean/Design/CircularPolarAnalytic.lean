/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularActionCoordinates

/-! # Analyticity of polar coordinates at positive action -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Real Rotation Set Control

theorem polar_analytic (A B : ℝ) (x : Plane) (hx : 0 < x.2) :
    AnalyticAt ℝ (polarPoint A B) x := by
  apply ContDiffAt.analyticAt
  unfold polarPoint ellipse ellipseX ellipseY
  fun_prop (disch := exact hx.ne')

end PlasmaLean.Circular.Construction.Flow
