/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingWeakPressure

/-! # The pressure residual on a space of magnetic traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields MeasureTheory Vacuum Axis Fields.QSRank
open CoilControl SmoothBoundary PhaseData
open scoped RealInnerProductSpace


variable {E Y P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A trace space and a scalar pressure space with bounded point evaluation
and a bounded product. The fields are divided by the common field scale. -/
structure TraceProduct (E Y : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  field : AnglePoint → E →L[ℝ] Space
  row : AnglePoint → Y →L[ℝ] ℝ
  faithful : ∀ y, (∀ z, row z y = 0) → y = 0
  dot : E →L[ℝ] E →L[ℝ] Y
  dot_eval : ∀ z u v, row z (dot u v) = ⟪field z u,field z v⟫
  one : Y
  one_eval : ∀ z, row z one = 1

namespace TraceProduct
variable (t : TraceProduct E Y)

def residual (c : ℝ) (a b : P → E) (x : P) : Y :=
  (1/2 : ℝ) • (t.dot (b x) (b x) - t.dot (a x) (a x)) - c • t.one

theorem eval_residual (c : ℝ) (a b : P → E) (x : P) (z : AnglePoint) :
    t.row z (t.residual c a b x) =
      (‖t.field z (b x)‖^2 - ‖t.field z (a x)‖^2)/2 - c := by
  simp only [residual,map_sub,map_smul,t.dot_eval,t.one_eval,smul_eq_mul,real_inner_self_eq_norm_sq]
  ring

theorem residual_zero (c : ℝ) (a b : P → E) (x : P) :
    t.residual c a b x = 0 ↔
      ∀ z, ‖t.field z (b x)‖^2 - ‖t.field z (a x)‖^2 = 2*c := by
  constructor
  · intro h z
    have e := t.eval_residual c a b x z
    rw [h,map_zero] at e
    linarith
  · intro h
    apply t.faithful
    intro z
    rw [t.eval_residual,h]
    ring

theorem smooth [NormedAddCommGroup P] [NormedSpace ℝ P] (c : ℝ) {a b : P → E} {x : P}
    (ca : ContDiffAt ℝ 1 a x) (cb : ContDiffAt ℝ 1 b x) :
    ContDiffAt ℝ 1 (t.residual c a b) x := by
  unfold residual
  exact (contDiffAt_const.smul (((t.dot.contDiff.contDiffAt.comp x cb).clm_apply cb).sub
    ((t.dot.contDiff.contDiffAt.comp x ca).clm_apply ca))).sub contDiffAt_const

end TraceProduct
end PlasmaLean.Circular.Construction.Flow.Persist
