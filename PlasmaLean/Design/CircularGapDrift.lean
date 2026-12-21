/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapDefs

/-! # The sign of a constant drift in a periodic potential -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Real

theorem drift_sign {v : ℝ × ℝ → ℝ} (cv : ContDiff ℝ 1 v)
    (pa : ∀ x y, v (x+2*π,y) = v (x,y)) (pu : ∀ x y, v (x,y+2*π) = v (x,y))
    (d : ℝ × ℝ) {c : ℝ} (nonpos : ∀ p, c + fderiv ℝ v p d ≤ 0) : c ≤ 0 := by
  have cp := (isCompact_Icc (a := 0) (b := 2*π)).prod
    (isCompact_Icc (a := 0) (b := 2*π))
  obtain ⟨p,_,high⟩ := cp.exists_isMaxOn
    ⟨(0,0),left_mem_Icc.mpr two_pi_pos.le,left_mem_Icc.mpr two_pi_pos.le⟩
    cv.continuous.continuousOn
  have mx : IsLocalMax v p := by
    apply Eventually.of_forall
    rintro ⟨x,y⟩
    obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos x 0
    obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos y 0
    rw [zero_add] at hm hn
    have a : Function.Periodic (fun z => v (z,y-n • (2*π))) (2*π) := fun z => pa z _
    have u : Function.Periodic (fun z => v (x,z)) (2*π) := pu x
    have e : v (x-m • (2*π),y-n • (2*π)) = v (x,y) :=
      (a.sub_zsmul_eq (x := x) m).trans (u.sub_zsmul_eq (x := y) n)
    exact e.symm.trans_le (high ⟨Ico_subset_Icc_self hm,Ico_subset_Icc_self hn⟩)
  simpa [mx.fderiv_eq_zero] using nonpos p

end PlasmaLean.Circular.CoilControl
