/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistAnnulus

/-! # Recovering cylindrical velocity from the physical tangent -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields Real Axis

open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation

theorem cylindrical {y : ℝ → Plane} {v : Space} {t w : ℝ}
    (pw : 0 < w) (rad : 0 < 1+(y t).1) (dy : DifferentiableAt ℝ y t)
    (h : HasDerivAt (fun s => point (s,y s)) (w⁻¹ • v) t) :
    0 < angular t v ∧ HasDerivAt y
      (((1+(y t).1)*radial t v / angular t v, (1+(y t).1)*v 2 / angular t v) : Plane) t := by
  have d := dy.hasDerivAt
  have dx : HasDerivAt (fun s => (y s).1) (deriv y t).1 t := d.fst
  have dz : HasDerivAt (fun s => (y s).2) (deriv y t).2 t := d.snd
  have a := ((dx.const_add 1).fun_smul (circle_deriv t)).fun_add
    (dz.smul_const (coordVec 2))
  have e := congrArg (fun z : Space => w • z) (h.unique a)
  simp only [smul_inv_smul₀ pw.ne'] at e
  have ang : angular t v = w * (1+(y t).1) := by
    rw [e]
    simp [angular,tangent,circle,coordVec]
    linear_combination w*(1+(y t).1)*sin_sq_add_cos_sq t
  have r : radial t v = w * (deriv y t).1 := by
    rw [e]
    simp [Axis.radial,tangent,circle,coordVec]
    linear_combination w*(deriv y t).1*sin_sq_add_cos_sq t
  have z : v 2 = w * (deriv y t).2 := by
    rw [e]
    simp [tangent,circle,coordVec]
  rw [ang,r,z]
  refine ⟨mul_pos pw rad,?_⟩
  convert d using 1
  ext <;> dsimp <;> field_simp

end PlasmaLean.Circular.Construction.Flow.Persist
