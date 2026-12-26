/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphVectorTraces

/-! # Pressure variation from tangential measurements alone -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric


open Frequency


theorem pressure_component (i : CurvedFace) (q : Plane)
    {B F : Space → Space} (b : FaceVacuum i B) (f : FaceVacuum i F)
    (agree : ∀ x, B (i.toTestFace.map x) = F (i.toTestFace.map x))
    {v : Plane} (tv : fderiv ℝ i.toTestFace.map q v = F (i.toTestFace.map q))
    {W H Y : Space}
    (h : ⟪W,fderiv ℝ i.toTestFace.map q v⟫ =
      ⟪Y + fderiv ℝ B (i.toTestFace.map q) H,fderiv ℝ i.toTestFace.map q v⟫) :
    ⟪W - fderiv ℝ F (i.toTestFace.map q) H,F (i.toTestFace.map q)⟫ =
      ⟪Y,F (i.toTestFace.map q)⟫ := by
  have d : DifferentiableAt ℝ i.toTestFace.map q := (i.ak q trivial).differentiableAt
  have e : B ∘ i.toTestFace.map = F ∘ i.toTestFace.map := funext agree
  have p := congrArg (fun Z : Plane → Space => fderiv ℝ Z q v) e
  simp only [fderiv_comp q (b.diff q) d,fderiv_comp q (f.diff q) d,
    ContinuousLinearMap.comp_apply,tv] at p
  rw [tv,inner_add_left] at h
  rw [inner_sub_left,h,
    inner_apply_symm_of_curlOp_eq_zero (L := fderiv ℝ B _) (b.curl q) H,
    inner_apply_symm_of_curlOp_eq_zero (L := fderiv ℝ F _) (f.curl q) H,p,add_sub_cancel_right]

theorem tangential_pressure (i : CurvedFace) {l μ p r : ℝ}
    (jump : i.BaseJump l μ p r) (pl : 0 < l)
    (fx : FaceVacuum i i.X) (fy : FaceVacuum i i.Y)
    {B C X Y : Space → Space} (fb : FaceVacuum i B) (fc : FaceVacuum i C)
    (bx : ∀ x, B (i.toTestFace.map x) = i.X (i.toTestFace.map x))
    (cy : ∀ x, C (i.toTestFace.map x) = i.Y (i.toTestFace.map x))
    {g : Label} {q : Plane} {A D : ℝ → Space} {u v : Space}
    (a0 : A 0 = i.X (i.toTestFace.map q)) (d0 : D 0 = i.Y (i.toTestFace.map q))
    (da : HasDerivAt A u 0) (dd : HasDerivAt D v 0)
    (du : ∀ e, ⟪u,fderiv ℝ i.toTestFace.map q e⟫ =
      ⟪X (i.toTestFace.map q) + fderiv ℝ B (i.toTestFace.map q) (i.velocity g q),
        fderiv ℝ i.toTestFace.map q e⟫)
    (dv : ∀ e, ⟪v,fderiv ℝ i.toTestFace.map q e⟫ =
      ⟪Y (i.toTestFace.map q) + fderiv ℝ C (i.toTestFace.map q) (i.velocity g q),
        fderiv ℝ i.toTestFace.map q e⟫) :
    HasDerivAt (fun t => (‖D t‖^2 - ‖A t‖^2)/2) (shapeRow i g X Y q) 0 := by
  let U := fun _ : Space => u - fderiv ℝ i.X (i.toTestFace.map q) (i.velocity g q)
  let V := fun _ : Space => v - fderiv ℝ i.Y (i.toTestFace.map q) (i.velocity g q)
  have hu := pressure_component i q fb fx bx (i.components.1 q) (du _)
  have hv := pressure_component i q fc fy cy (i.components.2 q) (dv _)
  have e : shapeRow i g X Y q = shapeRow i g U V q := by
    simp only [shapeRow,U,V,hu,hv]
  rw [e]
  exact i.material_row jump pl.ne' (fx.diff q) (fy.diff q) (fx.curl q) (fy.curl q)
    (i.velocity_normal g q) a0 d0 (by simpa [U] using da) (by simpa [V] using dd)

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
