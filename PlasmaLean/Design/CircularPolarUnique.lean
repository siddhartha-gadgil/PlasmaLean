/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularActionCoordinates

/-! # Uniqueness of an action on a periodic polar graph -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Real Control

/-- A point of a positive periodic polar graph has the prescribed
action for every representative of its angle. -/
theorem polar_unique {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hab : A*B=2)
    {f : ℝ → ℝ} (per : Function.Periodic f (2*π)) {x : Plane} (hx : 0 < x.2)
    {β : ℝ} (hb : 0 < f β) (eq : polarPoint A B x = polarPoint A B (β,f β)) :
    x.2 = f x.1 := by
  have he : x.2 = f β := by
    rw [← polar_energy hA hB hab x hx,eq]
    exact polar_energy hA hB hab (β,f β) hb
  simp only [polarPoint,he] at eq
  have hv := smul_right_injective Plane (sqrt_pos.mpr hb).ne' eq
  have hc : cos x.1 = cos β := mul_left_cancel₀ hA.ne' (congrArg Prod.fst hv)
  have hs : sin x.1 = sin β := mul_left_cancel₀ (neg_ne_zero.mpr hB.ne') (congrArg Prod.snd hv)
  have h : cos (x.1-β) = 1 := by
    rw [cos_sub,hc,hs,← sq,← sq,add_comm,sin_sq_add_cos_sq]
  obtain ⟨n,hn⟩ := (Real.cos_eq_one_iff _).mp h
  have ht : x.1 = β + n • (2*π) := by rw [zsmul_eq_mul]; linarith
  rw [ht,(per.zsmul n) β,he]

end PlasmaLean.Circular.Construction.Flow
