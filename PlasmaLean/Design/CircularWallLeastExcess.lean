/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallHodgeShellEndpoints

/-! # Energy excess over the least shell field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter

private theorem shell_square {D : Set Space} {u : ShellL2 D} {F : Space → Space}
    (eq : ⇑u =ᵐ[volume.restrict D] F) :
    (∫ x in D, ‖F x‖^2) = ‖u‖^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [eq] with x hx
  rw [real_inner_self_eq_norm_sq,hx]

private theorem shell_diff_square {D : Set Space} {u v : ShellL2 D} {F G : Space → Space}
    (eu : ⇑u =ᵐ[volume.restrict D] F) (ev : ⇑v =ᵐ[volume.restrict D] G) :
    (∫ x in D, ‖F x - G x‖^2) = ‖u-v‖^2 := by
  apply shell_square (u := u-v) (F := fun x => F x - G x)
  filter_upwards [Lp.coeFn_sub u v,eu,ev] with x hx hu hv
  simp only [hx,Pi.sub_apply,hu,hv]

theorem LeastShell.excess {D : Set Space} {v : ShellL2 D} {B : Space → Space}
    (a : LeastShell D B v) (cp : IsCompact D) (cb : ContinuousOn B D) :
    (∫ x in D, ‖B x‖^2) = (∫ x in D, ‖v x‖^2) + ∫ x in D, ‖B x - v x‖^2 := by
  have mb := shell_mem cp cb
  rw [shell_square mb.coeFn_toLp, shell_square (u := v) EventuallyEq.rfl,
    shell_diff_square (v := v) mb.coeFn_toLp EventuallyEq.rfl]
  apply a.2.2
  intro F _
  exact integral_congr_ae (mb.coeFn_toLp.mono fun x e => by dsimp only; rw [e])

theorem LeastShell.relative_excess {D : Set Space} {v : ShellL2 D} {B Y : Space → Space}
    (a : LeastShell D B v) (cp : IsCompact D) (cb : ContinuousOn B D) (test : ClosedTest D Y) :
    (∫ x in D, ‖B x - Y x‖^2) =
      (∫ x in D, ‖v x - Y x‖^2) + ∫ x in D, ‖B x - v x‖^2 := by
  have mb := shell_mem cp cb
  have my := test.mem cp
  rw [shell_diff_square mb.coeFn_toLp my.coeFn_toLp,
    shell_diff_square (u := v) EventuallyEq.rfl my.coeFn_toLp, norm_sub_sq_real, norm_sub_sq_real,
    shell_inner _ my, shell_inner _ my, a.1 Y test, ← shell_square mb.coeFn_toLp,
    ← shell_square (u := v) EventuallyEq.rfl, a.excess cp cb]
  have e : (∫ x in D, inner ℝ (mb.toLp B x) (Y x)) = ∫ x in D, inner ℝ (B x) (Y x) :=
    integral_congr_ae (mb.coeFn_toLp.mono fun x m => by dsimp only; rw [m])
  rw [e]
  ring

end Persist

end PlasmaLean.Circular.Construction.Flow
