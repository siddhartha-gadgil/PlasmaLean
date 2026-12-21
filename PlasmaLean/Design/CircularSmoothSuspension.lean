/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSuspension

/-! # Smoothness across the seam of a suspended field-line graph -/

public section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

theorem TurnData.smooth_suspend {p : Poly} {F : Flow p (2*π)} {Z : ℝ → Plane} {ι : ℝ}
    (h : TurnData F Z ι) (cz : ContDiff ℝ 17 Z)
    (sm : ∀ x, ∀ t ∈ Ioo (-(2*π)) (2*π),
      ContDiffAt ℝ 17 (fun y : ℝ × Plane => F.u y.2 y.1) (t,Z x)) :
    ContDiff ℝ 17 (Function.uncurry (F.suspend Z ι)) := by
  apply contDiff_iff_contDiffAt.mpr
  rintro ⟨x,φ⟩
  let a := fun y : ℝ × ℝ => turnAngle φ+(y.2-φ)
  let v := fun y : ℝ × ℝ => (a y,Z (y.1-a y*ι))
  have cv : ContDiff ℝ 17 v := by unfold v a; fun_prop
  have cf : ContDiffAt ℝ 17 (fun y : ℝ × Plane => F.u y.2 y.1) (v (x,φ)) := by
    simpa [v,a] using sm (x-turnAngle φ*ι) _ (turn_open φ)
  apply (cf.comp (x,φ) cv.contDiffAt).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.eventually (h.local_chart φ)] with y hy
  exact hy y.1

end PlasmaLean.Circular.Construction.Flow
