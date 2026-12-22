/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallGraphComparison

/-! # Uniform separation of a graph from an irrational invariant curve -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


theorem graph_side {f : ℝ → ℝ} {b : ℝ} (cf : Continuous f)
    (per : Function.Periodic f (2*π)) (irr : Irrational b) (pos : 0 < f 0)
    (step : ∀ t, f t = 0 → f (t+2*π*b) = 0) : ∃ m : ℝ, 0 < m ∧ ∀ t, m ≤ f t := by
  obtain ⟨a,ha,lo⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2*π)).exists_isMinOn
    (nonempty_Icc.mpr two_pi_pos.le) cf.continuousOn
  refine ⟨f a,?_,?_⟩
  · by_contra! h
    obtain ⟨s,_,hs⟩ := intermediate_value_Icc' ha.1 cf.continuousOn
      (show 0 ∈ Icc (f a) (f 0) from ⟨h,pos.le⟩)
    let _ : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
    let Ω := 2*π*b
    have hd : DenseRange (fun n : ℕ => n • (Ω : AddCircle (2*π))) := by
      apply denseRange_zsmul_iff_nsmul.mp
      apply AddCircle.denseRange_zsmul_coe_iff.mpr
      simpa [Ω,two_pi_pos.ne'] using irr
    have zero (n : ℕ) : f (s+n • Ω) = 0 := by
      induction n with
      | zero => simpa using hs
      | succ n ih => rw [succ_nsmul,← add_assoc]; exact step _ ih
    have op : IsOpen ((fun v : ℝ => (v : AddCircle (2*π))) '' {v | f (s+v) ≠ 0}) :=
      QuotientAddGroup.isOpenMap_coe _
        (isOpen_ne_fun (cf.comp (continuous_const.add continuous_id)) continuous_const)
    obtain ⟨n,v,hv,e⟩ := hd.exists_mem_open op
      ⟨_,-s,by simpa using pos.ne',rfl⟩
    change (v : AddCircle (2*π)) = n • (Ω : AddCircle (2*π)) at e
    rw [← AddCircle.coe_nsmul] at e
    obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp e)
    apply hv
    rw [← per.sub_zsmul_eq k,hk,add_sub_assoc,sub_sub_cancel]
    exact zero n
  · intro t
    obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos t 0
    rw [zero_add] at hk
    exact (lo (Ico_subset_Icc_self hk)).trans_eq (per.sub_zsmul_eq k)

end PlasmaLean.Circular.Construction.Flow.Persist
