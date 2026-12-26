/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFrameRecovery

/-! # Test the recovered angular derivative against a scalar function -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.SmoothBoundary
open Set Filter Topology Fields MeasureTheory Real Forms Construction.Flow
open Construction.Flow.Persist Axis Construction.Flow.PhaseData Vacuum
open scoped RealInnerProductSpace



open Newton


theorem frameRemainder_cont (i : CurvedFace) {r s : Label}
    (cr : ContDiff ℝ 1 r) (cs : ContDiff ℝ 1 s) :
    Continuous (frameRemainder i r s) := by
  have cu : Continuous i.U := i.frame.choose_spec.choose_spec.1.continuous
  have cv : Continuous i.V := i.frame.choose_spec.choose_spec.2.1.continuous
  exact ((cr.continuous_fderiv one_ne_zero).clm_apply cu).add
    ((cs.continuous_fderiv one_ne_zero).clm_apply cv)

def angularTest (h w : Label) (d : AnglePoint) :=
  cell (fun q => w q * fderiv ℝ h q d)

theorem ShapeTrace.test {i : CurvedFace} {h r s w : Label} {X Y : Space → Space}
    (tx : ShapeTrace i i.X h X) (ty : ShapeTrace i i.Y h Y)
    (cx : Continuous X) (cy : Continuous Y)
    (ch : ContDiff ℝ 1 h) (cr : ContDiff ℝ 1 r) (cs : ContDiff ℝ 1 s) (cw : Continuous w)
    (d : AnglePoint) (frame : ∀ q, i.area q • (r q • i.U q + s q • i.V q) = d) :
    angularTest h w d = cell (w*r*flux i X) + cell (w*s*flux i Y) +
      weightedRow i h (w*frameRemainder i r s) := by
  have c₁ := (cw.mul cr.continuous).mul (flux_cont i cx)
  have c₂ := (cw.mul cs.continuous).mul (flux_cont i cy)
  have c₃ := ((jac_cont i.toClockFace).mul ch.continuous).mul (cw.mul (frameRemainder_cont i cr cs))
  have c := cw.mul ((ch.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := d)))
  erw [angularTest,cell_eq c,cell_eq c₁,cell_eq c₂,weightedRow,
    ← integral_add (cell_integrable c₁) (cell_integrable c₂),
    ← integral_add ((cell_integrable c₁).add (cell_integrable c₂)) (cell_integrable c₃)]
  apply integral_congr_ae
  filter_upwards with q
  simp only [Pi.mul_apply,Pi.add_apply,tx.recover ty (ch.differentiable one_ne_zero)
    (cr.differentiable one_ne_zero) (cs.differentiable one_ne_zero) d frame]
  unfold CurvedFace.area
  ring

end PlasmaLean.Circular.CoilControl.SmoothBoundary
