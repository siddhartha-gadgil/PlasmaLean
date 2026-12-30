/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNormalMaterial
public import PlasmaLean.Design.CircularMovingGraphMaterialPressure

/-! # The shape row from the physical normal derivatives -/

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

theorem normal_pressure (i : CurvedFace) {l μ p r : ℝ}
    (jump : i.BaseJump l μ p r) (pl : 0 < l)
    (fx : FaceVacuum i i.X) (fy : FaceVacuum i i.Y)
    {B C X Y : Space → Space} (fb : FaceVacuum i B) (fc : FaceVacuum i C)
    (bx : ∀ x, B (i.toTestFace.map x) = i.X (i.toTestFace.map x))
    (cy : ∀ x, C (i.toTestFace.map x) = i.Y (i.toTestFace.map x))
    {g : Label} {q : Plane} {A D : ℝ → Space} {u v : Space}
    (a0 : A 0 = i.X (i.toTestFace.map q)) (d0 : D 0 = i.Y (i.toTestFace.map q))
    (da : HasDerivAt A u 0) (dd : HasDerivAt D v 0)
    (du : ∀ e, ⟪u,fderiv ℝ i.toTestFace.map q e⟫ =
      ⟪X (i.toTestFace.map q) + fderiv ℝ B (i.toTestFace.map q) (normalRateMap i g q),
        fderiv ℝ i.toTestFace.map q e⟫)
    (dv : ∀ e, ⟪v,fderiv ℝ i.toTestFace.map q e⟫ =
      ⟪Y (i.toTestFace.map q) + fderiv ℝ C (i.toTestFace.map q) (normalRateMap i g q),
        fderiv ℝ i.toTestFace.map q e⟫) :
    HasDerivAt (fun t => (‖D t‖^2 - ‖A t‖^2)/2) (shapeRow i g X Y q) 0 := by
  let U := fun _ : Space => u - fderiv ℝ i.X (i.toTestFace.map q) (normalRateMap i g q)
  let V := fun _ : Space => v - fderiv ℝ i.Y (i.toTestFace.map q) (normalRateMap i g q)
  have hu := pressure_component i q fb fx bx (i.components.1 q) (du _)
  have hv := pressure_component i q fc fy cy (i.components.2 q) (dv _)
  have e : shapeRow i g X Y q = shapeRow i g U V q := by
    simp only [shapeRow,U,V,hu,hv]
  rw [e]
  exact i.material_row jump pl.ne' (fx.diff q) (fy.diff q) (fx.curl q) (fy.curl q)
    (normal_value i g q) a0 d0 (by simpa [U] using da) (by simpa [V] using dd)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem normal_material_pressure (i : CurvedFace) {l μ p r : ℝ}
    (jump : i.BaseJump l μ p r) (pl : 0 < l)
    (fx : FaceVacuum i i.X) (fy : FaceVacuum i i.Y)
    {B C X Y : Space → Space} (fb : FaceVacuum i B) (fc : FaceVacuum i C)
    (bx : ∀ x, B (i.toTestFace.map x) = i.X (i.toTestFace.map x))
    (cy : ∀ x, C (i.toTestFace.map x) = i.Y (i.toTestFace.map x))
    {g : Label} {q : Plane} {A D : E → VectorModes} {d : E}
    (a0 : vectorEval (s := 18) (by norm_num) q (A 0) = B (i.toTestFace.map q))
    (d0 : vectorEval (s := 18) (by norm_num) q (D 0) = C (i.toTestFace.map q))
    (ha : NormalMaterial i B X d g A q) (hd : NormalMaterial i C Y d g D q) :
    HasDerivAt (fun t : ℝ => (‖vectorEval (s := 18) (by norm_num) q (D (t • d))‖^2 -
      ‖vectorEval (s := 18) (by norm_num) q (A (t • d))‖^2)/2) (shapeRow i g X Y q) 0 := by
  obtain ⟨u,da,du⟩ := ha
  obtain ⟨v,dd,dv⟩ := hd
  exact normal_pressure i jump pl fx fy fb fc bx cy
    (by simpa using a0.trans (bx q)) (by simpa using d0.trans (cy q)) da dd du dv

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
