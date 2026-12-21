/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPrepareExistence

/-! # Uniform bounds from a compact fundamental rectangle -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Real

theorem bounded_periodic {s : ℝ} {f : Angular} (hs : 0 < s)
    (hol : ∀ z ∈ strip s, DifferentiableAt ℂ f z)
    (pa : ∀ x y : ℂ, f (x+2*Real.pi,y) = f (x,y))
    (pu : ∀ x y : ℂ, f (x,y+2*Real.pi) = f (x,y)) :
    ∃ A : ℝ, 0 ≤ A ∧ StripFunction (s/2) A f := by
  let K := {x : ℂ | x.re ∈ Icc 0 (2*π) ∧ x.im ∈ Icc (-(s/2)) (s/2)}
  have cp : IsCompact K :=
    Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.2
      (isCompact_Icc.prod isCompact_Icc)
  have inside (x : ℂ) (hx : x ∈ K) : |x.im| < s :=
    (abs_le.mpr hx.2).trans_lt (half_lt_self hs)
  have cf : ContinuousOn f (K ×ˢ K) := fun z hz =>
    (hol z ⟨inside _ hz.1,inside _ hz.2⟩).continuousAt.continuousWithinAt
  obtain ⟨A,hA⟩ := (cp.prod cp).exists_bound_of_continuousOn cf
  have reduce (x : ℂ) (hx : |x.im| < s/2) :
      ∃ n : ℤ, x - n • (2*(π:ℂ)) ∈ K := by
    obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos x.re 0
    refine ⟨n,?_,?_⟩
    · simpa [zsmul_eq_mul] using Ico_subset_Icc_self hn
    · simpa [zsmul_eq_mul] using abs_le.mp hx.le
  refine ⟨max A 0,le_max_right _ _,fun z hz => hol z
    ⟨hz.1.trans (half_lt_self hs),hz.2.trans (half_lt_self hs)⟩,?_,pa,pu⟩
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  obtain ⟨m,hm⟩ := reduce x hx
  obtain ⟨n,hn⟩ := reduce y hy
  have a : Function.Periodic (fun t => f (t,y)) (2*(π:ℂ)) := fun t => pa t y
  have b : Function.Periodic (fun t => f (x-m • (2*(π:ℂ)),t)) (2*(π:ℂ)) := pu _
  rw [← (show f (x-m • (2*(π:ℂ)),y) = f (x,y) from (a.zsmul m).sub_eq x),
    ← (show f (x-m • (2*(π:ℂ)),y-n • (2*(π:ℂ))) = _ from (b.zsmul n).sub_eq y)]
  exact (hA _ ⟨hm,hn⟩).trans (le_max_left _ _)

end PlasmaLean.Circular.CoilControl.Newton
