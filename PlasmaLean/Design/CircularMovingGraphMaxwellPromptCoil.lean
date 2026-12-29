/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptWork

/-! # Magnetic energy in the presence of the coil field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff Interval

namespace Prompt


open Bath.Burn.Rel.Flight.Species (readB)
open RelBackground

theorem real_add_magnetic {U : State} (p : RealState U) {H : Space → Space}
    (h : MemLp H 2 volume) : RealState (U + coilState h) := by
  filter_upwards [p,Lp.coeFn_add U (coilState h),coil_ae h] with x a b c i
  rw [b,Pi.add_apply,c,PiLp.add_apply,Complex.add_im,a]
  fin_cases i <;> simp [magnetic]

theorem magnetic_sq {U : State} (p : RealState U) {H : Space → Space} (h : MemLp H 2 volume) :
    ‖U + coilState h‖ ^ 2 - ‖electric U‖ ^ 2 =
      ∫ z, ‖readB (U z) + H z‖ ^ 2 := by
  have q : electric (U + coilState h) = electric U := by
    rw [electric,electric,map_add,magnetic_parity (coil_ae h),add_add_add_comm,
      add_neg_cancel,add_zero]
  rw [← partition,q,add_sub_cancel_left,induction_integral (real_add_magnetic p h)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add U (coilState h),coil_ae h] with x a b
  rw [a,Pi.add_apply,b,map_add,read_magnetic]

theorem magnetic_sq_int (U : State) {H : Space → Space} (h : MemLp H 2 volume) :
    Integrable (fun z => ‖readB (U z) + H z‖ ^ 2) := by
  have m := (readB.comp_memLp U).add h
  exact (memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mp m

theorem magnetic_change {U V : State} (p : RealState U) (q : RealState V)
    (m : reverse U = -U) {H : Space → Space} (h : MemLp H 2 volume) :
    (∫ z, ‖readB (V z) + H z‖ ^ 2 - ‖readB (U z) + H z‖ ^ 2) =
      (‖V + coilState h‖ ^ 2 - ‖U + coilState h‖ ^ 2) - ‖electric V‖ ^ 2 := by
  rw [integral_sub (magnetic_sq_int V h) (magnetic_sq_int U h),← magnetic_sq p h,
    ← magnetic_sq q h,electric_zero m,norm_zero]
  ring


end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
