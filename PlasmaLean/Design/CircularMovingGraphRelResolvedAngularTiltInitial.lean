/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltGeometric

/-! # Initial bounds for every meridian and time jet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

variable {y : ℕ → ℝ → ℝ → ℝ} {r : ℝ}

theorem controlled_zero (r : ℝ) : ControlledAt r (fun _ _ => 0) :=
  ⟨0,le_rfl,fun _ _ _ => by simp⟩

theorem Chain.initial_zero (c : Chain y) (p : r ∈ Ioo (0:ℝ) 1) (k : ℕ) :
    ControlledAt r (fun n => jet y 0 k n 0) := by
  induction k with
  | zero =>
    refine ControlledAt.step p ((c.regular 0 0 0).space 0).continuous (controlled_zero r) ?_
    intro n z
    rw [c.initial_step,Nat.cast_zero,zero_mul]
  | succ k h =>
    refine ControlledAt.step p ((c.regular 0 (k+1) 0).space 0).continuous
      (h.mul p.1.le (fun _ => ((k+1:ℕ):ℝ)) continuous_const) ?_
    exact fun n z => c.initial_step (k+1) n z

theorem initial_drift (p : r ∈ Ioo (0:ℝ) 1) {j : ℕ}
    (h : ∀ k, ControlledAt r (fun n => jet y j k n 0)) (k : ℕ) :
    ControlledAt r (fun n z => meridian k (jet y j k n 0) z) := by
  have a := (h (k+2)).mul p.1.le (fun z => 1-z^2) (by fun_prop)
  have b := (h (k+1)).mul p.1.le (fun z => -((4+2*(k:ℝ))*z)) (by fun_prop)
  have d := (h k).mul p.1.le (fun _ => -(((k:ℝ)+1)*((k:ℝ)+2))) continuous_const
  convert (a.add p.1.le b).add p.1.le d using 1
  funext n z
  rw [jet_space y j (k+1),jet_space y j k]
  unfold meridian dz
  ring

theorem Chain.initial_bound (c : Chain y) (p : r ∈ Ioo (0:ℝ) 1) (j k : ℕ) :
    ControlledAt r (fun n => jet y j k n 0) := by
  induction j generalizing k with
  | zero => exact c.initial_zero p k
  | succ j h =>
    induction k with
    | zero =>
      refine ControlledAt.step p ((c.regular (j+1) 0 0).space 0).continuous
        ((initial_drift p h 0).later p.1) ?_
      intro n z
      rw [c.jet_time,c.jet_time,c.row,add_comm]
    | succ k b =>
      refine ControlledAt.step p ((c.regular (j+1) (k+1) 0).space 0).continuous
        (((initial_drift p h (k+1)).later p.1).add p.1.le
          (b.mul p.1.le (fun _ => ((k+1:ℕ):ℝ)) continuous_const)) ?_
      intro n z
      rw [c.jet_time,c.jet_time,c.jet_time,c.equation,Nat.succ_sub_one]
      ring

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
