/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularNewtonDomain
public import PlasmaLean.Design.CircularTiltSquare

/-! # Uniqueness of the poloidal period at fixed frequency -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl

theorem TiltGraph.period_eq {H V : ℝ × ℝ → ℝ → ℝ} {l L m M ω b e : ℝ}
    (X : TiltGraph H V l L ω b) (Y : TiltGraph H V l L ω e)
    (pl : 0 < l) (pm : 0 < m) (pM : 0 < M) (d : X.Curvature Y m M) : b = e := by
  have h := (X.quadratic Y pl pm pM d).1
  rw [sub_self,mul_zero] at h
  by_contra ne
  exact (not_lt_of_ge h) (mul_pos (mul_pos pm (sq_pos_of_pos pl))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm ne))))

namespace Newton

theorem period_eq {H V : Ham} {m M ω b e : ℝ} (U : Domain H V m M)
    (pm : 0 < m) (pM : 0 < M) (X : TiltGraph H V (1/2) 2 ω b)
    (Y : TiltGraph H V (1/2) 2 ω e) (ix : ∀ z, (z,X.mom z) ∈ U.S)
    (iy : ∀ z, (z,Y.mom z) ∈ U.S) : b = e :=
  X.period_eq Y (by norm_num) pm pM
    ⟨fun z p hp => U.diff z p (U.segment z _ _ (ix z) (iy z) p hp),
      fun z p hp => U.curv z p (U.segment z _ _ (ix z) (iy z) p hp)⟩

end Newton

end PlasmaLean.Circular.CoilControl
