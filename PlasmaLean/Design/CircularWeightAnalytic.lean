/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPolarDet

/-! # Analyticity of the section weight and planar Jacobian -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control

theorem weight_analytic {p : Poly} {z : Plane} (hz : 0 < 1+z.1) :
    AnalyticAt ℝ (weight p) z := by
  let C := fun y : Plane => position 0 y.1 y.2
  have c : ContDiffAt ℝ ⊤ C z := by unfold C position; fun_prop
  have f : ContDiffAt ℝ ⊤ (target p ∘ C) z :=
    (target_analytic p (position_mem 0 z.1 z.2 hz)).contDiffAt.comp z c
  have e : weight p = fun y => (target p ∘ C) y 1 := by
    funext y
    simp [weight,density,angular,C]
  rw [e]
  exact ((contDiffAt_piLp 2).mp f 1).analyticAt

theorem analytic_det {C : Plane → Plane} {x : Plane} (h : AnalyticAt ℝ C x) :
    AnalyticAt ℝ (fun y => (fderiv ℝ C y).det) x := by
  have d : ContDiffAt ℝ ⊤ (fderiv ℝ C) x := (h.contDiffAt (n := ⊤)).fderiv_right (by simp)
  have a (v : Plane) := d.clm_apply (contDiffAt_const (c := v))
  simp_rw [plane_det_formula]
  exact ((((a (1,0)).fst.mul (a (0,1)).snd).sub
    ((a (0,1)).fst.mul (a (1,0)).snd))).analyticAt

end PlasmaLean.Circular.Construction.Flow
