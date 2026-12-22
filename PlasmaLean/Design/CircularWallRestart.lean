/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallUnique

/-! # Restarting the iteration at a translated return -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

variable {P : Angles → Angles} {Z X Y : ℂ → Angles} {v w u : Angles}
  {Ω ω b t d e r E : ℝ}

def addReturn (P : Angles → Angles) (v : Angles) (x : Angles) := P x+v

theorem WallTrial.restart (h : WallTrial P Z X v Ω b d e) (rw' : RealPair w)
    (res : ∀ z : ℂ, |z.im| < b → ‖residual (addReturn P v) (fun t => X t+w) ω z‖ ≤ E) :
    WallTrial (addReturn P v) (fun t => X t+w) (fun t => X t+w) 0 ω b 0 E := by
  refine ⟨rfl,fun z hz => (h.hol z hz).add_const w,?_,⟨?_,?_,h.periods.density⟩,
    by simp [RealPair],by simp,by simp,by simp,?_⟩
  · intro x
    simp [RealPair,(h.real x).1,(h.real x).2,rw'.1,rw'.2]
  · intro z
    rw [h.periods.curve,add_right_comm]
  · intro z
    unfold addReturn
    rw [h.periods.ret,add_right_comm]
  · simpa using res

theorem WallTrial.combine (h : WallTrial P Z X v Ω b d e)
    (k : WallTrial (addReturn P v) (fun t => X t+w) Y u ω t r E) (le : t ≤ b) :
    WallTrial P (fun t => Z t+w) Y (v+u) ω t (d+r) E := by
  refine ⟨k.pin.trans (by rw [h.pin]),k.hol,k.real,
    ⟨k.periods.curve,h.periods.ret,h.periods.density⟩,?_,
    (norm_add_le _ _).trans (add_le_add h.size k.size),?_,?_,?_⟩
  · simp [RealPair,h.vr.1,h.vr.2,k.vr.1,k.vr.2]
  · intro z hz
    have bd := norm_sub_le_norm_sub_add_norm_sub (Y z) (X z+w) (Z z+w)
    rw [add_sub_add_right_eq_sub] at bd
    exact bd.trans ((add_le_add (k.near z hz) (h.near z (hz.trans_le le))).trans_eq
      (add_comm _ _))
  · intro z hz
    have bd := k.slope z hz
    rw [deriv_add_const] at bd ⊢
    exact (norm_sub_le_norm_sub_add_norm_sub _ (deriv X z) _).trans
      ((add_le_add bd (h.slope z (hz.trans_le le))).trans_eq (add_comm _ _))
  · simpa only [addReturn,add_assoc] using k.small

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
