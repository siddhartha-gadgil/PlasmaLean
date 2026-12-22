/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCylinder

/-! # Joint continuity of the derivatives in the collar energy -/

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

def normalDx (F : ℝ → Plane → ℂ) (r : ℝ) (z : Plane) :=
  deriv (fun t => F t z) r

theorem cylinder_smooth {F : ℝ → Plane → ℂ}
    (cf : ContDiff ℝ 1 (Function.uncurry F)) :
    (∀ w, Continuous (fun p : ℝ × Plane => faceDx (F p.1) w p.2)) ∧
    Continuous (Function.uncurry (normalDx F)) := by
  let D := fderiv ℝ (Function.uncurry F)
  have c (v : ℝ × Plane) : Continuous (fun p => D p v) :=
    (cf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  constructor
  · intro w
    apply (c (0,w)).congr
    rintro ⟨r,z⟩
    have d := (cf.differentiable one_ne_zero (r,z)).hasFDerivAt.comp z
      ((hasFDerivAt_const (𝕜 := ℝ) r z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z))
    have e := congrArg (fun l : Plane →L[ℝ] ℂ => l w) d.fderiv
    exact e.symm
  apply (c (1,0)).congr
  rintro ⟨r,z⟩
  have d := (cf.differentiable one_ne_zero (r,z)).hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_id' r).prodMk (hasDerivAt_const r z))
  exact d.deriv.symm

theorem smooth_face {F : ℝ → Plane → ℂ}
    (cf : ContDiff ℝ 1 (Function.uncurry F)) (r : ℝ) : ContDiff ℝ 1 (F r) :=
  cf.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ 1 (fun z : Plane => (r,z)))

end Persist

end PlasmaLean.Circular.Construction.Flow
