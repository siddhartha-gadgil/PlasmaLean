/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingShapeCalculus
public import PlasmaLean.Design.CircularMovingBaseJump

/-! # Material boundary pressure variation with arbitrary tangential drift -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.CurvedFace
open Set Filter Topology Fields Vacuum Forms CoilControl.SmoothBoundary
open CoilControl CoilControl.Newton
open scoped RealInnerProductSpace

variable (i : CurvedFace) {L μ p r : ℝ} {q : AnglePoint}

/-- The constant jump kills the derivative along every tangent direction. -/
theorem jump_tangent (base : i.BaseJump L μ p r) (hl : L ≠ 0)
    (dx : DifferentiableAt ℝ i.X (i.toTestFace.map q))
    (dy : DifferentiableAt ℝ i.Y (i.toTestFace.map q))
    {T : Space} (ht : ⟪T,i.N q⟫ = 0) :
    ⟪fderiv ℝ i.Y (i.toTestFace.map q) T,i.Y (i.toTestFace.map q)⟫ =
    ⟪fderiv ℝ i.X (i.toTestFace.map q) T,i.X (i.toTestFace.map q)⟫ := by
  obtain ⟨v,hv⟩ := SmoothBoundary.tangent_of_normal_zero i q ht
  let path := fun t : ℝ => i.toTestFace.map (q + t • v)
  have e : path 0 = i.toTestFace.map q := by simp [path]
  have line : HasDerivAt (fun t : ℝ => q + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add q)
  have d : DifferentiableAt ℝ i.toTestFace.map q := (i.ak q trivial).differentiableAt
  have dp : HasDerivAt path T 0 := by
    rw [← hv]
    have h : HasFDerivAt i.toTestFace.map (fderiv ℝ i.toTestFace.map q) (q + (0:ℝ) • v) := by
      simpa using d.hasFDerivAt
    exact h.comp_hasDerivAt 0 line
  rw [← e] at dx dy
  have u := (dy.hasFDerivAt.comp_hasDerivAt 0 dp).norm_sq
  have z := (dx.hasFDerivAt.comp_hasDerivAt 0 dp).norm_sq
  have c : (fun t => ‖i.Y (path t)‖^2 - ‖i.X (path t)‖^2) =
      fun _ => (2*μ*(p-r))/L^2 := by
    funext t
    have b := base (q+t • v)
    simp only [Pi.smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at b
    rw [eq_div_iff (pow_ne_zero 2 hl)]
    unfold path
    linarith only [b]
  have cc : HasDerivAt (fun t => ‖i.Y (path t)‖^2 - ‖i.X (path t)‖^2) 0 0 := by
    rw [c]
    exact hasDerivAt_const _ _
  have zero := (u.sub z).unique cc
  simp only [Function.comp_apply,e] at zero
  rw [real_inner_comm,real_inner_comm (i.X _)]
  linarith

/-- The trace paths have material derivatives. Their common tangential drift
cancels from the pressure derivative by the reference jump equation. -/
theorem material_row (base : i.BaseJump L μ p r) (hl : L ≠ 0)
    (dx : DifferentiableAt ℝ i.X (i.toTestFace.map q))
    (dy : DifferentiableAt ℝ i.Y (i.toTestFace.map q))
    (cx : fieldCurl i.X (i.toTestFace.map q) = 0)
    (cy : fieldCurl i.Y (i.toTestFace.map q) = 0)
    {g : Label} {H : Space} (hn : ⟪H,i.N q⟫ = g q)
    {X Y : Space → Space} {A C : ℝ → Space}
    (a0 : A 0 = i.X (i.toTestFace.map q)) (c0 : C 0 = i.Y (i.toTestFace.map q))
    (da : HasDerivAt A (X (i.toTestFace.map q) + fderiv ℝ i.X (i.toTestFace.map q) H) 0)
    (dc : HasDerivAt C (Y (i.toTestFace.map q) + fderiv ℝ i.Y (i.toTestFace.map q) H) 0) :
    HasDerivAt (fun t => (‖C t‖^2 - ‖A t‖^2)/2) (shapeRow i g X Y q) 0 := by
  have ht : ⟪H - g q • i.N q,i.N q⟫ = 0 := by
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,i.unit,hn]
    ring
  have dr := i.jump_tangent base hl dx dy ht
  have bx := acceleration_bend (K := i.toTestFace.map) i.ak i.frame.choose_spec.choose_spec.1 dx i.components.1 (i.normal q)
  have by' := acceleration_bend (K := i.toTestFace.map) i.ak i.frame.choose_spec.choose_spec.2.1 dy i.components.2 (i.normal q)
  have sx := inner_apply_symm_of_curlOp_eq_zero (L := fderiv ℝ i.X (i.toTestFace.map q))
    cx (i.N q) (i.X (i.toTestFace.map q))
  have sy := inner_apply_symm_of_curlOp_eq_zero (L := fderiv ℝ i.Y (i.toTestFace.map q))
    cy (i.N q) (i.Y (i.toTestFace.map q))
  simp only [map_sub,map_smul,inner_sub_left,real_inner_smul_left,sx,sy,bx,by'] at dr
  have h := (dc.norm_sq.sub da.norm_sq).div_const 2
  rw [c0,a0,real_inner_comm _ (i.Y _),real_inner_comm _ (i.X _),
    inner_add_left,inner_add_left] at h
  convert h using 1
  unfold shapeRow jump CurvedFace.U CurvedFace.V
  linarith only [dr]

end PlasmaLean.Circular.Construction.Flow.Persist.CurvedFace
