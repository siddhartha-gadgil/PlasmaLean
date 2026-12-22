/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallUnique

/-! # Changing the reference curve of a translated trial -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries


namespace WallTrial
variable {P : Angles → Angles} {Z X Y : ℂ → Angles} {v u w : Angles}
  {Ω ω b b' d e r E : ℝ}

theorem restrict (h : WallTrial P Z X v Ω b d e) (le : b' ≤ b) :
    WallTrial P Z X v Ω b' d e :=
  ⟨h.pin,fun z hz => h.hol z (hz.trans_le le),h.real,h.periods,h.vr,h.size,
    fun z hz => h.near z (hz.trans_le le),fun z hz => h.slope z (hz.trans_le le),
    fun z hz => h.small z (hz.trans_le le)⟩

theorem translate (h : WallTrial P Z X v Ω b d e) (rw' : RealPair w)
    (bd : ∀ z : ℂ, |z.im| < b → ‖residual (fun x => P x+v) (fun t => X t+w) ω z‖ ≤ E) :
    WallTrial P (fun t => Z t+w) (fun t => X t+w) v ω b d E := by
  refine ⟨by rw [h.pin],fun z hz => (h.hol z hz).add_const w,?_,
    ⟨?_,h.periods.ret,h.periods.density⟩,h.vr,h.size,?_,?_,bd⟩
  · intro t
    simp [RealPair,(h.real t).1,(h.real t).2,rw'.1,rw'.2]
  · intro z
    rw [h.periods.curve,add_right_comm]
  · intro z hz
    rw [add_sub_add_right_eq_sub]
    exact h.near z hz
  · intro z hz
    simpa only [deriv, fderiv_add_const] using h.slope z hz

theorem rebase (h : WallTrial P Z X v Ω b d e)
    (h' : WallTrial P (fun t => X t+w) Y u ω b' r E) (le : b' ≤ b) :
    WallTrial P (fun t => Z t+w) Y u ω b' (d+r) E := by
  have pd := (norm_nonneg v).trans h.size
  refine ⟨h'.pin.trans (congrArg (· + w) h.pin),h'.hol,h'.real,h'.periods,h'.vr,
    h'.size.trans (le_add_of_nonneg_left pd),?_,?_,h'.small⟩
  · intro z hz
    have a := norm_sub_le_norm_sub_add_norm_sub (Y z) (X z+w) (Z z+w)
    rw [add_sub_add_right_eq_sub] at a
    rw [add_comm d r]
    exact a.trans (add_le_add (h'.near z hz) (h.near z (hz.trans_le le)))
  · intro z hz
    rw [add_comm d r]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (deriv (fun t => X t+w) z) _).trans
      (add_le_add (h'.slope z hz) ?_)
    simpa only [deriv, fderiv_add_const] using h.slope z (hz.trans_le le)

end WallTrial
end RotationSeries

end PlasmaLean.Circular.Construction.Flow
