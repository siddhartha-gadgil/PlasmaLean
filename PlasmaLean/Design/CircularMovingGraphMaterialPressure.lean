/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRealizedMaterial
public import PlasmaLean.Design.CircularMovingGraphPressureComponent

/-! # Pressure jump derivative along a graph ray -/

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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem material_pressure (i : CurvedFace) {l μ p r : ℝ}
    (jump : i.BaseJump l μ p r) (pl : 0 < l)
    (fx : FaceVacuum i i.X) (fy : FaceVacuum i i.Y)
    {B C X Y : Space → Space} (fb : FaceVacuum i B) (fc : FaceVacuum i C)
    (bx : ∀ x, B (i.toTestFace.map x) = i.X (i.toTestFace.map x))
    (cy : ∀ x, C (i.toTestFace.map x) = i.Y (i.toTestFace.map x))
    {g : Label} {q : Plane} {A D : E → VectorModes} {d : E}
    (a0 : vectorEval (s := 18) (by norm_num) q (A 0) = B (i.toTestFace.map q))
    (d0 : vectorEval (s := 18) (by norm_num) q (D 0) = C (i.toTestFace.map q))
    (ha : MaterialTrace i B X d g A q) (hd : MaterialTrace i C Y d g D q) :
    HasDerivAt (fun t : ℝ => (‖vectorEval (s := 18) (by norm_num) q (D (t • d))‖^2 -
      ‖vectorEval (s := 18) (by norm_num) q (A (t • d))‖^2)/2) (shapeRow i g X Y q) 0 := by
  obtain ⟨u,da,du⟩ := ha
  obtain ⟨v,dd,dv⟩ := hd
  exact tangential_pressure i jump pl fx fy fb fc bx cy
    (by simpa using a0.trans (bx q)) (by simpa using d0.trans (cy q)) da dd du dv

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
