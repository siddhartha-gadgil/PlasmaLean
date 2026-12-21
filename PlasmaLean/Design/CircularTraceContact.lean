/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTraceSpace

/-! # Period comparison by a contact point of closed tangent forms -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}

open Fields Forms Contract
open scoped RealInnerProductSpace


variable {K X Y : ℝ × ℝ → Space} {m l : ℝ}

theorem TraceForm.zero_period (h : TraceForm K X 1 0) : ∃ q, X q = 0 := by
  obtain ⟨_,_,_,tan,F,cf,fx,ft,df⟩ := h
  have cp := (isCompact_Icc (a := 0) (b := 2*π)).prod
    (isCompact_Icc (a := 0) (b := 2*π))
  obtain ⟨q,_,maximum⟩ := cp.exists_isMaxOn
    ⟨(0,0),left_mem_Icc.mpr two_pi_pos.le,left_mem_Icc.mpr two_pi_pos.le⟩ cf.continuous.continuousOn
  have peak : IsLocalMax F q := by
    apply Eventually.of_forall
    rintro ⟨x,t⟩
    obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos x 0
    obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos t 0
    rw [zero_add] at hn hk
    have ex : Function.Periodic (fun x => F (x,t-k • (2*π))) (2*π) := fun _ => fx _ _
    have et : Function.Periodic (fun t => F (x,t)) (2*π) := fun t => by simpa using ft x t
    have e : F (x-n • (2*π),t-k • (2*π)) = F (x,t) :=
      (ex.sub_zsmul_eq (x := x) n).trans (et.sub_zsmul_eq (x := t) k)
    change F (x,t) ≤ F q
    rw [← e]
    exact maximum ⟨Ico_subset_Icc_self hn,Ico_subset_Icc_self hk⟩
  obtain ⟨v,hv⟩ := tan q
  refine ⟨q,inner_self_eq_zero.mp (show ⟪X q,X q⟫ = 0 from ?_)⟩
  have a := df q v
  rw [hv,peak.fderiv_eq_zero] at a
  exact a

theorem TraceForm.contact (x : TraceForm K X 1 m) (y : TraceForm K Y 1 l) (hl : l ≠ 0) :
    ∃ q, X q = (m/l) • Y q := by
  have h := x.add (y.smul (-(m/l)))
  rw [neg_mul,div_mul_cancel₀ _ hl,add_neg_cancel] at h
  obtain ⟨q,hq⟩ := h.zero_period
  exact ⟨q,sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hq)⟩

theorem TraceForm.period_lt (x : TraceForm K X 1 m) (y : TraceForm K Y 1 l) (hl : 0 < l)
    (strict : ∀ q, ‖X q‖^2 < ‖Y q‖^2) : |m| < l := by
  obtain ⟨q,e⟩ := x.contact y hl.ne'
  have h := strict q
  rw [e,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos hl] at h
  by_contra! le
  have b := (one_le_div hl).mpr le
  exact (not_lt_of_ge (pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left
    (norm_nonneg (Y q)) b) 2)) h

end PlasmaLean.Circular.Construction.Flow
