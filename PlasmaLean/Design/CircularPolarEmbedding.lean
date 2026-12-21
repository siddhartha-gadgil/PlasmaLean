/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCircleTheorem

/-! # Injectivity of a lifted invariant circle modulo the angular period -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Real Control

theorem polar_embedding {A B s r : ℝ} (hA : 0 < A) (hB : 0 < B) (hab : A*B=2)
    (hs : s ≠ 0) {e : OpenPartialHomeomorph Plane Plane} {H : ℝ ≃ₜ ℝ} {V : ℝ → ℝ}
    (cv : Continuous V) (per : ∀ t, H (t+2*π) = H t + 2*π) (pv : Function.Periodic V (2*π))
    (pos : ∀ t, 0 < r+V t) (tgt : ∀ t, s • polarPoint A B (H t,r+V t) ∈ e.target) :
    let X := fun t => e.symm (s • polarPoint A B (H t,r+V t))
    Continuous X ∧ Function.Periodic X (2*π) ∧
      ∀ x y, X x = X y → ∃ n : ℤ, x = y + n • (2*π) := by
  intro X
  refine ⟨?_,?_,?_⟩
  · have c : Continuous (fun t => s • polarPoint A B (H t,r+V t)) := by
      unfold polarPoint ellipse ellipseX ellipseY
      fun_prop
    exact e.symm.continuousOn.comp_continuous c tgt
  · intro t
    simp only [X,per t,pv t,polarPoint,ellipse,ellipseX,ellipseY,cos_add_two_pi,sin_add_two_pi]
  intro x y h
  have eq := smul_right_injective Plane hs (e.symm.injOn (tgt x) (tgt y) h)
  have he : r + V x = r + V y := by
    exact (polar_energy hA hB hab (H x,r+V x) (pos x)).symm.trans
      ((congrArg (energy A B) eq).trans (polar_energy hA hB hab (H y,r+V y) (pos y)))
  simp only [polarPoint,he] at eq
  have hv := smul_right_injective Plane (sqrt_pos.mpr (pos y)).ne' eq
  have hc : cos (H x) = cos (H y) := mul_left_cancel₀ hA.ne' (congrArg Prod.fst hv)
  have sn : sin (H x) = sin (H y) := mul_left_cancel₀ (neg_ne_zero.mpr hB.ne') (congrArg Prod.snd hv)
  have ht : cos (H x-H y) = 1 := by
    rw [cos_sub,hc,sn,← sq,← sq,add_comm,sin_sq_add_cos_sq]
  obtain ⟨n,hn⟩ := (Real.cos_eq_one_iff _).mp ht
  have hp : Function.Periodic (fun t => H t - t) (2*π) := by
    intro t
    simp only [per t,add_sub_add_right_eq_sub]
  have hl : H x = H y + n • (2*π) := by rw [zsmul_eq_mul]; linarith
  refine ⟨n,H.injective ?_⟩
  have hz : H (y+n • (2*π)) - (y+n • (2*π)) = H y-y := hp.zsmul n y
  linarith

end PlasmaLean.Circular.Construction.Flow
