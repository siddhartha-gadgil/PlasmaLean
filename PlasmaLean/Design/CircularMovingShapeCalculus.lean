/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingWeakPressure

/-! # The magnetic pressure row as an actual directional derivative

Angle heights are measured along the inward unit normal. The jump is the
derivative in the opposite direction. The two fixed-point field derivatives
are Eulerian variations, in the same units as the reference fields.
-/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.CurvedFace
open Set Filter Topology Fields Vacuum Forms CoilControl.SmoothBoundary
open CoilControl CoilControl.Newton
open scoped RealInnerProductSpace

theorem moving_deriv {p : ℝ → Space} {x w : Space} (p0 : p 0 = x)
    (dp : HasDerivAt p w 0) {U : ℝ → Space → Space} {B : Space → Space}
    (u0 : U 0 = B) (du : DifferentiableAt ℝ (Function.uncurry U) (0,x))
    {X : Space} (ux : HasDerivAt (fun t => U t x) X 0) :
    DifferentiableAt ℝ B x ∧ HasDerivAt (fun t => U t (p t)) (X + fderiv ℝ B x w) 0 := by
  subst x
  subst B
  have base : DifferentiableAt ℝ (U 0) (p 0) :=
    du.comp (p 0) ((differentiableAt_const 0).prodMk differentiableAt_id)
  let L := fderiv ℝ (Function.uncurry U) (0,p 0)
  have total : HasDerivAt (fun t => U t (p t)) (L (1,w)) 0 :=
    du.hasFDerivAt.comp_hasDerivAt (f := fun t => (t,p t)) 0 ((hasDerivAt_id' (0:ℝ)).prodMk dp)
  have fixed : HasDerivAt (fun t => U t (p 0)) (L (1,0)) 0 :=
    du.hasFDerivAt.comp_hasDerivAt (f := fun t => (t,p 0)) 0 ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const 0 (p 0)))
  have path : HasDerivAt (fun t => U 0 (p t)) (L (0,w)) 0 :=
    du.hasFDerivAt.comp_hasDerivAt (f := fun t => ((0:ℝ),p t)) 0 ((hasDerivAt_const 0 (0:ℝ)).prodMk dp)
  rw [show ((1:ℝ),w) = ((1:ℝ),(0:Space)) + (0,w) by simp,
    map_add,fixed.unique ux,path.unique (base.hasFDerivAt.comp_hasDerivAt 0 dp)] at total
  exact ⟨base,total⟩

theorem moving_energy {K N : Map3} {W : Plane → Plane} {B : Space → Space}
    (ak : AnalyticOnNhd ℝ K univ) (aw : AnalyticOnNhd ℝ W univ)
    {q : Plane} (cb : fieldCurl B (K q) = 0)
    (vel : ∀ z, fderiv ℝ K z (W z) = B (K z))
    (normal : ∀ v, ⟪fderiv ℝ K q v,N q⟫ = 0)
    {g : ℝ} {p : ℝ → Space} (p0 : p 0 = K q) (dp : HasDerivAt p (g • N q) 0)
    {U : ℝ → Space → Space} (u0 : U 0 = B)
    (du : DifferentiableAt ℝ (Function.uncurry U) (0,K q))
    {X : Space} (ux : HasDerivAt (fun t => U t (K q)) X 0) :
    HasDerivAt (fun t => ‖U t (p t)‖^2/2) (⟪X,B (K q)⟫ + g * bend K N W q) 0 := by
  obtain ⟨db,d⟩ := moving_deriv p0 dp u0 du ux
  have b := acceleration_bend ak aw db vel normal
  have sym := inner_apply_symm_of_curlOp_eq_zero (L := fderiv ℝ B (K q)) cb (N q) (B (K q))
  have h := d.norm_sq.div_const 2
  rw [u0,p0,map_smul,real_inner_comm,inner_add_left,real_inner_smul_left,sym,b] at h
  convert h using 1
  ring

variable (i : CurvedFace)

theorem shape_row_deriv {q : AnglePoint}
    (cx : fieldCurl i.X (i.toTestFace.map q) = 0)
    (cy : fieldCurl i.Y (i.toTestFace.map q) = 0)
    {g : Label} {X Y : Space → Space} {p : ℝ → Space} (p0 : p 0 = i.toTestFace.map q)
    (dp : HasDerivAt p (g q • i.N q) 0)
    {U V : ℝ → Space → Space} (u0 : U 0 = i.X) (v0 : V 0 = i.Y)
    (du : DifferentiableAt ℝ (Function.uncurry U) (0,i.toTestFace.map q))
    (dv : DifferentiableAt ℝ (Function.uncurry V) (0,i.toTestFace.map q))
    (ux : HasDerivAt (fun t => U t (i.toTestFace.map q)) (X (i.toTestFace.map q)) 0)
    (vy : HasDerivAt (fun t => V t (i.toTestFace.map q)) (Y (i.toTestFace.map q)) 0) :
    HasDerivAt (fun t => ‖V t (p t)‖^2/2 - ‖U t (p t)‖^2/2)
      (shapeRow i g X Y q) 0 := by
  have dx := moving_energy (K := i.toTestFace.map) i.ak i.frame.choose_spec.choose_spec.1 cx i.components.1
    (i.normal q) p0 dp u0 du ux
  have dy := moving_energy (K := i.toTestFace.map) i.ak i.frame.choose_spec.choose_spec.2.1 cy i.components.2
    (i.normal q) p0 dp v0 dv vy
  convert dy.sub dx using 1
  unfold shapeRow jump CurvedFace.U CurvedFace.V
  ring


/-- Pressure with common field scale `L` and permeability `μ`, with the inner
magnetic pressure entering positively as in the pressure balance equation. -/
theorem shape_pressure_deriv {q : AnglePoint}
    (cx : fieldCurl i.X (i.toTestFace.map q) = 0)
    (cy : fieldCurl i.Y (i.toTestFace.map q) = 0)
    {g : Label} {X Y : Space → Space} {p : ℝ → Space} (p0 : p 0 = i.toTestFace.map q)
    (dp : HasDerivAt p (g q • i.N q) 0)
    {U V : ℝ → Space → Space} (u0 : U 0 = i.X) (v0 : V 0 = i.Y)
    (du : DifferentiableAt ℝ (Function.uncurry U) (0,i.toTestFace.map q))
    (dv : DifferentiableAt ℝ (Function.uncurry V) (0,i.toTestFace.map q))
    (ux : HasDerivAt (fun t => U t (i.toTestFace.map q)) (X (i.toTestFace.map q)) 0)
    (vy : HasDerivAt (fun t => V t (i.toTestFace.map q)) (Y (i.toTestFace.map q)) 0)
    (L μ : ℝ) {P : ℝ → ℝ} {dP : ℝ} (d : HasDerivAt P dP 0) :
    HasDerivAt (fun t => P t + (‖L • U t (p t)‖^2 - ‖L • V t (p t)‖^2)/(2*μ))
      (dP - L^2 / μ * shapeRow i g X Y q) 0 := by
  have h := i.shape_row_deriv (g := g) (X := X) (Y := Y) cx cy p0 dp u0 v0 du dv ux vy
  convert d.sub (h.const_mul (L^2 / μ)) using 1
  funext t
  simp only [Pi.sub_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,div_eq_mul_inv,mul_inv_rev]
  ring

end PlasmaLean.Circular.Construction.Flow.Persist.CurvedFace
