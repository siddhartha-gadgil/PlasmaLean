/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTraceVariation

/-! # Pressure paths allowing tangential changes of surface labels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.TraceProduct
open Set Filter Topology Fields MeasureTheory Vacuum Axis Fields.QSRank
open CoilControl SmoothBoundary PhaseData

variable {E Y P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable (t : TraceProduct E Y) (i : CurvedFace) (a b : P → E)

/-- Only the derivative of the pressure difference is used in the linear equation. -/
def PressurePath (r : ℝ → P) (g : AnglePoint → ℝ) (X Y : Space → Space) : Prop :=
  ∀ z, HasDerivAt (fun s => (‖t.field z (b (r s))‖^2 - ‖t.field z (a (r s))‖^2)/2)
    (shapeRow i g X Y z) 0

theorem row_variation (c : ℝ) {r : ℝ → P} {g : AnglePoint → ℝ} {X Y : Space → Space}
    (h : t.PressurePath i a b r g X Y) (z : AnglePoint) :
    HasDerivAt (fun s => t.row z (t.residual c a b (r s))) (shapeRow i g X Y z) 0 := by
  apply ((h z).sub_const c).congr_of_eventuallyEq
  filter_upwards with s
  rw [t.eval_residual]

theorem Motion.pressurePath {r : ℝ → P} {g : AnglePoint → ℝ} {X Y : Space → Space}
    (h : t.Motion i a b r g X Y) : t.PressurePath i a b r g X Y := by
  intro z
  apply (t.variation i a b 0 h z).congr_of_eventuallyEq
  filter_upwards with s
  rw [t.eval_residual]
  ring

end PlasmaLean.Circular.Construction.Flow.Persist.TraceProduct
