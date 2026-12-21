/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapDrift
public import PlasmaLean.Design.CircularGapPotential

/-! # Tangent covectors at a periodic extremum in tilted labels -/

@[expose] public section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Real

private theorem periodic_critical {v : ℝ × ℝ → ℝ} (cv : ContDiff ℝ 1 v)
    (pa : ∀ x y, v (x+2*π,y) = v (x,y)) (pu : ∀ x y, v (x,y+2*π) = v (x,y)) :
    ∃ p, fderiv ℝ v p = 0 := by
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
  exact ⟨p,mx.fderiv_eq_zero⟩

theorem tilt_critical {F A : ℝ × ℝ → ℝ} {b c : ℝ}
    (cf : ContDiff ℝ 1 F) (ca : ContDiff ℝ 1 A)
    (fa : ∀ x y, F (x+2*π,y) = F (x,y)+2*π*b)
    (fu : ∀ x y, F (x,y+2*π) = F (x,y)+2*π*c)
    (pa : ∀ x y, A (x+2*π,y) = A (x,y)+2*π)
    (pu : ∀ x y, A (x,y+2*π) = A (x,y)) :
    ∃ p, ∀ d : ℝ × ℝ, fderiv ℝ F p d = b*fderiv ℝ A p d + c*d.2 := by
  let G := F - b • A
  have cg : ContDiff ℝ 1 G := cf.sub (ca.const_smul b)
  have ga (x y : ℝ) : G (x+2*π,y) = G (x,y)+2*π*0 := by
    simp only [G, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, fa, pa]
    ring
  have gu (x y : ℝ) : G (x,y+2*π) = G (x,y)+2*π*c := by
    simp only [G, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, fu, pu]
    ring
  obtain ⟨v,cv,va,vu,e⟩ := affine_part cg ga gu
  obtain ⟨p,z⟩ := periodic_critical cv va vu
  refine ⟨p,fun d => ?_⟩
  have r := e p d
  have df := (cf.differentiable one_ne_zero p).hasFDerivAt
  have da := (ca.differentiable one_ne_zero p).hasFDerivAt
  have dg : fderiv ℝ G p = fderiv ℝ F p - b • fderiv ℝ A p :=
    (df.sub (da.const_smul b)).fderiv
  rw [dg,z] at r
  simp only [sub_apply,smul_apply,smul_eq_mul,zero_apply] at r
  linarith

end PlasmaLean.Circular.CoilControl
