/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPressureAE

/-! # Global Lipschitz potentials and a positive lower bound for the clock -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology


open Fields Forms Contract
open scoped RealInnerProductSpace

private theorem derivative_cell {F : ℝ × ℝ → ℝ} {m : ℝ}
    (fx : ∀ x t, F (x+2*π,t) = F (x,t)) (ft : ∀ x t, F (x,t+2*π) = F (x,t)+m)
    (q : ℝ × ℝ) : ∃ y ∈ Icc 0 (2*π) ×ˢ Icc 0 (2*π), fderiv ℝ F y = fderiv ℝ F q := by
  have shift (a : ℝ × ℝ) (c : ℝ) (h : ∀ q, F (q+a) = F q + c) (q : ℝ × ℝ) :
      fderiv ℝ F (q+a) = fderiv ℝ F q := by
    rw [← fderiv_comp_add_right,funext h,fderiv_add_const]
  obtain ⟨x,t⟩ := q
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos x 0
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos t 0
  rw [zero_add] at hn hk
  have ex : Function.Periodic (fun u => fderiv ℝ F (u,t-k • (2*π))) (2*π) := by
    intro u
    simpa using shift (2*π,0) 0 (by rintro ⟨a,b⟩; simp [fx]) (u,t-k • (2*π))
  have et : Function.Periodic (fun u => fderiv ℝ F (x,u)) (2*π) := by
    intro u
    simpa using shift (0,2*π) m (by rintro ⟨a,b⟩; simp [ft]) (x,u)
  exact ⟨(x-n • (2*π),t-k • (2*π)),⟨Ico_subset_Icc_self hn,Ico_subset_Icc_self hk⟩,
    (ex.sub_zsmul_eq (x := x) n).trans (et.sub_zsmul_eq (x := t) k)⟩

theorem TraceForm.lipschitz_potential {K Y : ℝ × ℝ → Space} {m : ℝ}
    (h : TraceForm K Y 1 m) :
    ∃ (F : ℝ × ℝ → ℝ) (C : NNReal), LipschitzWith C F ∧
      (∀ x t, F (x+2*π,t) = F (x,t)) ∧ (∀ x t, F (x,t+2*π) = F (x,t)+m) ∧
      ∀ q v, ⟪Y q,fderiv ℝ K q v⟫ = fderiv ℝ F q v := by
  obtain ⟨_,_,_,_,F,cf,fx,ft,d⟩ := h
  have cp := (isCompact_Icc (a := 0) (b := 2*π)).prod (isCompact_Icc (a := 0) (b := 2*π))
  obtain ⟨q,_,maximum⟩ := cp.exists_isMaxOn
    ⟨(0,0),left_mem_Icc.mpr two_pi_pos.le,left_mem_Icc.mpr two_pi_pos.le⟩
    (cf.continuous_fderiv (by norm_num)).norm.continuousOn
  refine ⟨F, ‖fderiv ℝ F q‖₊, ?_,fx,ft,d⟩
  apply lipschitzWith_of_nnNorm_fderiv_le (cf.differentiable (by norm_num))
  intro x
  obtain ⟨y,hy,e⟩ := derivative_cell fx ft x
  rw [← e]
  exact maximum hy

theorem IrrationalTorus.smooth_clock {p : Poly} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
    (h : IrrationalTorus p R z ι) :
    let K := torusMap R z
    ∃ (w : ℝ × ℝ → ℝ) (a : ℝ), 0 < a ∧ ContDiff ℝ 10 w ∧
      (∀ x u, w (x+2*π,u) = w (x,u)) ∧ (∀ x u, w (x,u+2*π) = w (x,u)) ∧
      ∀ q, a ≤ w q ∧ fderiv ℝ K q (ι,1) = w q • target p (K q) := by
  intro K
  obtain ⟨_,_,_,_,_,_,_,_,_,m,F,_,cf,fx,ft,d⟩ := h
  let w := fun q => fderiv ℝ F q (ι,1)
  have cw : ContDiff ℝ 10 w := (cf.fderiv_right (by norm_num : (10 : WithTop ℕ∞) + 1 ≤ 11)).clm_apply contDiff_const
  have shift (a : ℝ × ℝ) (c : ℝ) (p : ∀ q, F (q+a) = F q + c) (q : ℝ × ℝ) : w (q+a) = w q := by
    unfold w
    rw [← fderiv_comp_add_right,funext p,fderiv_add_const]
  have cp := (isCompact_Icc (a := 0) (b := 2*π)).prod (isCompact_Icc (a := 0) (b := 2*π))
  obtain ⟨q,_,minimum⟩ := cp.exists_isMinOn
    ⟨(0,0),left_mem_Icc.mpr two_pi_pos.le,left_mem_Icc.mpr two_pi_pos.le⟩ cw.continuous.continuousOn
  refine ⟨w,w q,?_,cw,?_,?_,?_⟩
  · obtain ⟨a,ha,_,eq⟩ := d q
    unfold w
    rw [eq]
    exact ha
  · intro x u
    simpa using shift (2*π,0) 0 (by rintro ⟨a,b⟩; simp [fx]) (x,u)
  · intro x u
    simpa using shift (0,2*π) m (by rintro ⟨a,b⟩; simpa using ft a b) (x,u)
  intro x
  obtain ⟨y,hy,e⟩ := derivative_cell fx ft x
  obtain ⟨a,_,eq,ea⟩ := d x
  unfold w
  exact ⟨by rw [← e]; exact minimum hy,by rw [ea]; exact eq⟩

theorem IrrationalTorus.positive_clock {p : Poly} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
    (h : IrrationalTorus p R z ι) :
    let K := torusMap R z
    ∃ (w : ℝ × ℝ → ℝ) (a : ℝ), 0 < a ∧ Continuous w ∧
      ∀ q, a ≤ w q ∧ fderiv ℝ K q (ι,1) = w q • target p (K q) := by
  obtain ⟨w,a,ha,cw,_,_,d⟩ := h.smooth_clock
  exact ⟨w,a,ha,cw.continuous,d⟩

theorem periodic_scalar_bound {f : ℝ × ℝ → ℝ} (cf : Continuous f)
    (fx : ∀ x t, f (x+2*π,t) = f (x,t)) (ft : ∀ x t, f (x,t+2*π) = f (x,t)) :
    ∃ M : ℝ, 0 < M ∧ ∀ q, |f q| ≤ M := by
  obtain ⟨M,b⟩ := ((isCompact_Icc (a := 0) (b := 2*π)).prod
    (isCompact_Icc (a := 0) (b := 2*π))).exists_bound_of_continuousOn cf.continuousOn
  refine ⟨|M|+1,by positivity,?_⟩
  rintro ⟨x,t⟩
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos x 0
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos t 0
  rw [zero_add] at hn hk
  have ex : Function.Periodic (fun x => f (x,t-k • (2*π))) (2*π) := fun _ => fx _ _
  have et : Function.Periodic (fun t => f (x,t)) (2*π) := ft x
  have eq : f (x-n • (2*π),t-k • (2*π)) = f (x,t) :=
    (ex.sub_zsmul_eq (x := x) n).trans (et.sub_zsmul_eq (x := t) k)
  rw [← eq,← Real.norm_eq_abs]
  exact (b _ ⟨Ico_subset_Icc_self hn,Ico_subset_Icc_self hk⟩).trans (by linarith [le_abs_self M])

end PlasmaLean.Circular.Construction.Flow
