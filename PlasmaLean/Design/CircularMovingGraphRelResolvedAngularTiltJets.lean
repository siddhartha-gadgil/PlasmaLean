/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltChain

/-! # Differentiating the tilted heat recurrence -/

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

variable {y : ℕ → ℝ → ℝ → ℝ}

theorem Chain.free (c : Chain y) (j k : ℕ) (t z : ℝ) :
    dt (jet y j k 0) t z = meridian k (jet y j k 0 t) z := by
  induction k generalizing z with
  | zero =>
    induction j generalizing t with
    | zero => exact c.first t z
    | succ j h =>
      rw [c.jet_time]
      have f : (fun s => dt (jet y j 0 0) s z) = fun s => meridian 0 (jet y j 0 0 s) z :=
        funext h
      exact (congrArg (fun p => deriv p t) f).trans ((c.regular j 0 0).meridianT 0 t z).deriv
  | succ k h =>
    rw [jet_space, (c.regular j k 0).commute]
    have f : dt (jet y j k 0) t = meridian k (jet y j k 0 t) := funext h
    exact (congrArg (fun p => deriv p z) f).trans ((c.regular j k 0).meridianZ k t z).deriv

theorem Chain.row (c : Chain y) (j n : ℕ) (t z : ℝ) :
    dt (jet y j 0 (n+1)) t z = meridian 0 (jet y j 0 (n+1) t) z +
      z * dt (jet y j 0 n) t z := by
  induction j generalizing t with
  | zero => exact c.next n t z
  | succ j h =>
    rw [c.jet_time,c.jet_time]
    have f : (fun s => dt (jet y j 0 (n+1)) s z) =
        fun s => meridian 0 (jet y j 0 (n+1) s) z + z * dt (jet y j 0 n) s z :=
      funext h
    exact (congrArg (fun p => deriv p t) f).trans
      (((c.regular j 0 (n+1)).meridianT 0 t z).add
        (((c.regular j 0 n).t.timeDeriv t z).const_mul z)).deriv

theorem Chain.equation (c : Chain y) (j k n : ℕ) (t z : ℝ) :
    dt (jet y j k (n+1)) t z = meridian k (jet y j k (n+1) t) z +
      z * dt (jet y j k n) t z + k * dt (jet y j (k-1) n) t z := by
  induction k generalizing z with
  | zero => simpa only [Nat.cast_zero,zero_mul,add_zero] using c.row j n t z
  | succ k h =>
    have f : dt (jet y j k (n+1)) t =
        fun u => meridian k (jet y j k (n+1) t) u +
          u * dt (jet y j k n) t u + k * dt (jet y j (k-1) n) t u := funext h
    have d := (((c.regular j k (n+1)).meridianZ k t z).add
      ((hasDerivAt_id' z).mul ((c.regular j k n).t.spaceDeriv t z))).add
        (((c.regular j (k-1) n).t.spaceDeriv t z).const_mul (k:ℝ))
    rw [jet_space,jet_space, Nat.succ_sub_one,(c.regular j k (n+1)).commute,
      (c.regular j k n).commute]
    refine ((congrArg (fun p => deriv p z) f).trans d.deriv).trans ?_
    cases k with
    | zero => simp; ring
    | succ k =>
      rw [Nat.succ_sub_one,← (c.regular j k n).commute,← jet_space y j k n]
      push_cast
      ring

theorem Chain.initial_step (c : Chain y) (k n : ℕ) (z : ℝ) :
    jet y 0 k (n+1) 0 z = z * jet y 0 k n 0 z + k * jet y 0 (k-1) n 0 z := by
  induction k generalizing z with
  | zero =>
    change y (n+1) 0 z = z * y n 0 z + (↑(0:ℕ):ℝ) * y n 0 z
    rw [c.initial,c.initial,Nat.cast_zero,zero_mul,add_zero,pow_succ']
  | succ k h =>
    have f : jet y 0 k (n+1) 0 = fun u => u * jet y 0 k n 0 u +
        k * jet y 0 (k-1) n 0 u := funext h
    have d := ((hasDerivAt_id' z).mul ((c.regular 0 k n).spaceDeriv 0 z)).add
      (((c.regular 0 (k-1) n).spaceDeriv 0 z).const_mul (k:ℝ))
    rw [jet_space,jet_space,Nat.succ_sub_one]
    refine ((congrArg (fun p => deriv p z) f).trans d.deriv).trans ?_
    cases k with
    | zero => simp; ring
    | succ k =>
      rw [Nat.succ_sub_one,← jet_space y 0 k n]
      push_cast
      ring

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
