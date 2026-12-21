/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPeriodicEikonal

/-! # Contact with differentiable periodic primitives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology


open Fields Forms Contract
open scoped RealInnerProductSpace

variable {A : (ℝ × ℝ) → (ℝ × ℝ →L[ℝ] Space)} {F H : ℝ × ℝ → ℝ} {m l : ℝ}

theorem dominated_contact (ca : Continuous A) (h : Dominated A F)
    (fx : ∀ x t, F (x+2*π,t) = F (x,t)) (ft : ∀ x t, F (x,t+2*π) = F (x,t)+m)
    (dh : Differentiable ℝ H)
    (hx : ∀ x t, H (x+2*π,t) = H (x,t)) (ht : ∀ x t, H (x,t+2*π) = H (x,t)+l)
    (hl : 0 < l) : ∃ q, ∀ v, (m/l)*fderiv ℝ H q v ≤ ‖A q v‖ := by
  let G := fun q => F q - (m/l)*H q
  have cg : Continuous G :=
    (h.local_lipschitz ca).continuous.sub (continuous_const.mul dh.continuous)
  have gx (x t : ℝ) : G (x+2*π,t) = G (x,t) := by simp only [G,fx,hx]
  have gt (x t : ℝ) : G (x,t+2*π) = G (x,t) := by
    simp only [G,ft,ht,mul_add,div_mul_cancel₀ _ hl.ne']
    ring
  have cp := (isCompact_Icc (a := 0) (b := 2*π)).prod
    (isCompact_Icc (a := 0) (b := 2*π))
  obtain ⟨q,_,minimum⟩ := cp.exists_isMinOn
    ⟨(0,0),left_mem_Icc.mpr two_pi_pos.le,left_mem_Icc.mpr two_pi_pos.le⟩ cg.continuousOn
  have low (y : ℝ × ℝ) : G q ≤ G y := by
    obtain ⟨x,t⟩ := y
    obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos x 0
    obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos t 0
    rw [zero_add] at hn hk
    have ex : Function.Periodic (fun x => G (x,t-k • (2*π))) (2*π) := fun _ => gx _ _
    have et : Function.Periodic (fun t => G (x,t)) (2*π) := gt x
    have e : G (x-n • (2*π),t-k • (2*π)) = G (x,t) :=
      (ex.sub_zsmul_eq (x := x) n).trans (et.sub_zsmul_eq (x := t) k)
    rw [← e]
    exact minimum ⟨Ico_subset_Icc_self hn,Ico_subset_Icc_self hk⟩
  refine ⟨q,fun v => ?_⟩
  apply le_of_forall_gt_imp_ge_of_dense
  intro M hm
  have c : Continuous (fun z => ‖A z v‖) := (ca.clm_apply continuous_const).norm
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp
    (c.continuousAt.preimage_mem_nhds (gt_mem_nhds hm))
  have tend : Tendsto (fun t : ℝ => q + t • v) (𝓝[>] 0) (𝓝 q) := by
    have ct : ContinuousAt (fun t : ℝ => q + t • v) 0 := by fun_prop
    simpa using ct.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  apply le_of_tendsto (((dh q).hasFDerivAt.const_mul (m/l)).hasLineDerivAt v).tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin,tend.eventually (Metric.ball_mem_nhds q hr)] with t ht hq
  have pt : 0 < t := ht
  rw [smul_eq_mul,inv_mul_le_iff₀ pt]
  refine le_trans ?_ (h q (q + t • v) (t*M) ?_)
  · have b := low (q + t • v)
    unfold G at b
    linarith
  intro z hz
  have hz' : ‖A z v‖ < M := sub ((convex_ball q r).segment_subset (Metric.mem_ball_self hr) hq hz)
  rw [add_sub_cancel_left,map_smul,norm_smul,Real.norm_of_nonneg pt.le]
  exact mul_le_mul_of_nonneg_left hz'.le pt.le


end PlasmaLean.Circular.Construction.Flow
