/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBadAlignment

/-! # Uniform separation of equal-speed traces from the seed line -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

private theorem jump_distance (X Y : Space) (eq : ‖X‖ = ‖Y‖) (l : ℝ) (p : 0 ≤ l) :
    ‖X - Y‖ / 2 ≤ ‖X - l • Y‖ := by
  have e := abs_norm_sub_norm_le X (l • Y)
  rw [eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg p,← one_sub_mul,abs_mul,
    abs_of_nonneg (norm_nonneg _)] at e
  have a := dist_triangle X (l • Y) Y
  simp only [dist_eq_norm] at a
  rw [show l • Y - Y = (l-1) • Y by rw [sub_smul,one_smul],norm_smul,
    Real.norm_eq_abs,abs_sub_comm l] at a
  linarith

theorem jump_angle {K B : Map3} {ω b x r β : ℝ} (h : MarkedSeed K B ω b)
    (tr : WindingTrace K B 0 x r β) (pr : 0 < r) (ne : ∀ z, tr.X z ≠ B z) :
    ∃ c : ℝ, 0 < c ∧ ∀ z, ∀ l : ℝ, c ≤ ‖tr.X z - l • B z‖ := by
  have shift (v : Plane) (d : ℝ) (pk : ∀ q, K (q+v) = K q)
      (pf : ∀ q, h.F (q+v) = h.F q+d) (q : Plane) : B (q+v) = B q := by
    have dk : fderiv ℝ K (q+v) = fderiv ℝ K q := by
      rw [← fderiv_comp_add_right,funext pk]
    have df : fderiv ℝ h.F (q+v) = fderiv ℝ h.F q := by
      rw [← fderiv_comp_add_right,funext pf,fderiv_add_const]
    rw [← h.gradient]
    unfold surfaceGrad
    rw [dk,df]
  have bx (s u : ℝ) : B (s+2*π,u) = B (s,u) := by
    simpa using shift (2*π,0) (2*π*b) (by rintro ⟨s,u⟩; simp [h.kx])
      (by rintro ⟨s,u⟩; simp [h.fx]) (s,u)
  have bu (s u : ℝ) : B (s,u+2*π) = B (s,u) := by
    simpa using shift (0,2*π) (2*π*h.c) (by rintro ⟨s,u⟩; simp [h.ku])
      (by rintro ⟨s,u⟩; simp [h.fu]) (s,u)
  have cb : Continuous B := by
    rw [← h.gradient]
    exact continuous_iff_continuousAt.mpr fun z =>
      (gradient_analytic h.ak h.af h.imm z trivial).continuousAt
  have cx : Continuous tr.X := continuous_iff_continuousAt.mpr fun z =>
    (tr.ax z trivial).continuousAt
  let D := fun z => min (‖tr.X z - B z‖/2) (‖tr.X z - -B z‖/2)
  have cd : Continuous D :=
    ((cx.sub cb).norm.div_const _).min ((cx.sub cb.neg).norm.div_const _)
  have pos (z : Plane) : 0 < D z := by
    have neg : tr.X z ≠ -B z := by
      intro e
      obtain ⟨a,pa,vel⟩ := h.vel z
      obtain ⟨v,w,pw,flow,_⟩ := tr.flow z
      have E : a • (v,w) = -((ω,1) : Plane) := h.imm z (by
        rw [map_smul,map_neg,flow,e,vel,smul_neg])
      have f := congrArg Prod.snd E
      change a*w = -(1:ℝ) at f
      linarith [mul_pos pa (pr.trans_le pw)]
    exact lt_min (half_pos (norm_sub_pos_iff.mpr (ne z))) (half_pos (norm_sub_pos_iff.mpr neg))
  obtain ⟨q,_,low⟩ := ((isCompact_Icc (a := 0) (b := 2*π)).prod
    (isCompact_Icc (a := 0) (b := 2*π))).exists_isMinOn
    ⟨(0,0),left_mem_Icc.mpr two_pi_pos.le,left_mem_Icc.mpr two_pi_pos.le⟩ cd.continuousOn
  refine ⟨D q,pos q,?_⟩
  rintro ⟨s,u⟩ l
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos s 0
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos u 0
  rw [zero_add] at hn hk
  have ex : Function.Periodic (fun y => D (y,u-k • (2*π))) (2*π) := by
    intro y
    simp [D,tr.xa,bx]
  have eu : Function.Periodic (fun y => D (s,y)) (2*π) := by
    intro y
    simp [D,tr.xu,bu]
  have E : D (s-n • (2*π),u-k • (2*π)) = D (s,u) :=
    (ex.sub_zsmul_eq (x := s) n).trans (eu.sub_zsmul_eq (x := u) k)
  refine (low (show (s-n • (2*π),u-k • (2*π)) ∈ _ from
    ⟨Ico_subset_Icc_self hn,Ico_subset_Icc_self hk⟩)).trans ?_
  rw [E]
  have eq : ‖tr.X (s,u)‖ = ‖B (s,u)‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simpa using tr.jump (s,u))
  rcases le_total 0 l with p|p
  · exact (min_le_left _ _).trans (jump_distance _ _ eq l p)
  · apply (min_le_right _ _).trans
    simpa using jump_distance (tr.X (s,u)) (-B (s,u)) (by rw [norm_neg,eq]) (-l) (neg_nonneg.mpr p)

end Persist

end PlasmaLean.Circular.Construction.Flow
