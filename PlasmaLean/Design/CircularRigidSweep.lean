/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGermConstruction

/-! # Analytic suspension and affine relabelling of the section -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open Fields Forms Contract
open scoped RealInnerProductSpace
open PlasmaLean.Circular.CoilControl.Newton

open scoped Topology

variable {p : Poly} {F : Flow p (2*π)} {Z : ℝ → Plane} {ι : ℝ}
    (h : TurnData F Z ι) (cz : AnalyticOnNhd ℝ Z univ)
    (sm : ∀ x, ∀ t ∈ Ioo (-(2*π)) (2*π),
      AnalyticAt ℝ (fun y : ℝ × Plane => F.u y.2 y.1) (t,Z x))
include h cz sm

/-- The time coordinate is affine in a local chart, even at a seam of the suspension. -/
theorem TurnData.analytic_suspend :
    AnalyticOnNhd ℝ (fun v : ℝ × ℝ => F.suspend Z ι v.1 v.2) univ := by
  rintro ⟨x,φ⟩ _
  let a := fun y : ℝ × ℝ => turnAngle φ+(y.2-φ)
  let v := fun y : ℝ × ℝ => (a y,Z (y.1-a y*ι))
  have c : ContDiff ℝ ⊤ Z := contDiff_iff_contDiffAt.mpr (fun z => (cz z (mem_univ _)).contDiffAt)
  have cv : ContDiff ℝ ⊤ v := by unfold v a; fun_prop
  have cf : AnalyticAt ℝ (fun y : ℝ × Plane => F.u y.2 y.1) (v (x,φ)) := by
    simpa [v,a] using sm (x-turnAngle φ*ι) _ (turn_open φ)
  apply (cf.comp cv.contDiffAt.analyticAt).congr
  filter_upwards [continuousAt_snd.eventually (h.local_chart φ)] with y hy
  exact (hy y.1).symm

/-- The integer shear, reversal and cylindrical embedding preserve analyticity. -/
theorem TurnData.analytic_torus (k : ℤ) :
    AnalyticOnNhd ℝ (torusMap (fun x t => 1+(F.suspend Z ι (k*t-x) t).1)
      (fun x t => (F.suspend Z ι (k*t-x) t).2)) univ := by
  let Y := fun v : ℝ × ℝ => F.suspend Z ι (k*v.2-v.1) v.2
  have sy : ContDiff ℝ ⊤ Y :=
    (show ContDiff ℝ ⊤ (Function.uncurry (F.suspend Z ι)) from
      contDiff_iff_contDiffAt.mpr (fun z => (h.analytic_suspend cz sm z (mem_univ _)).contDiffAt)).comp
      (f := fun v : ℝ × ℝ => (k*v.2-v.1,v.2)) (by fun_prop)
  intro v _
  apply ContDiffAt.analyticAt
  apply ContDiff.contDiffAt
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i
  · simpa [torusMap,cylPoint,Y] using
      ((contDiff_const (c := (1:ℝ))).add sy.fst).mul (contDiff_cos.comp contDiff_snd)
  · simpa [torusMap,cylPoint,Y] using
      ((contDiff_const (c := (1:ℝ))).add sy.fst).mul (contDiff_sin.comp contDiff_snd)
  · simpa [torusMap,cylPoint,Y] using sy.snd

end PlasmaLean.Circular.Construction.Flow
