/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackSheet

/-! # The temporary current sheet is divergence free -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.SmoothBoundary
open Set Filter Topology Fields MeasureTheory Real
open Forms Construction.Flow
open Construction.Flow.Persist Axis Construction.Flow.PhaseData Fields.QSRank Vacuum
open scoped RealInnerProductSpace Classical
open CurvedFace Design.RationalStellarator


private theorem sheet_lagrange (x n b u v : Space) (h : n = cross u v) :
    ⟪x,cross n b⟫ = ⟪b,u⟫ * ⟪x,v⟫ - ⟪b,v⟫ * ⟪x,u⟫ := by
  rw [h]
  simp [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
  ring

private theorem sheet_cycle (x n b : Space) :
    ⟪x,cross n b⟫ = ⟪cross b x,n⟫ := by
  simp [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
  ring

theorem sheet_divergence (i : CurvedFace) {Ω : Set Space} {B : Space → Space}
    (vac : VacuumField Ω B) (sub : range i.toTestFace.map ⊆ Ω)
    {φ : Space → ℝ} (cφ : ContDiff ℝ 1 φ) :
    (∫ q, ⟪gradient φ (i.toTestFace.map q),
      i.area q • cross (i.N q) (B (i.toTestFace.map q))⟫ ∂cellMeasure) = 0 := by
  let K := i.toTestFace.map
  let A := torusForm B i.R i.z
  let g := φ ∘ K
  have mem (q) : K q ∈ Ω := sub (mem_range_self q)
  have cb : ContDiff ℝ 1 (B ∘ K) :=
    contDiff_iff_contDiffAt.mpr fun q => (vac.analyticOnNhd _ (mem q)).contDiffAt.comp q
      (i.ak q trivial).contDiffAt
  have ca : ContDiff ℝ 1 A :=
    ((innerSL ℝ (E := Space)).contDiff.comp cb).clm_comp
      (i.periodic_c2.contDiff_torusMap.fderiv_right (by norm_num))
  have pa (v) : SmoothBoundary.Periodic (fun q => A q v) :=
    ⟨fun x y => by simpa [A] using DFunLike.congr_fun (i.periodic_c2.torusForm_add_θ B (x,y)) v,
     fun x y => by simpa [A] using DFunLike.congr_fun (i.periodic_c2.torusForm_add_φ B (x,y)) v⟩
  have symm := i.periodic_c2.fderiv_torusForm_symm vac.isOpen
    (vac.contDiffOn.of_le (by norm_num)) vac.curl_eq_zero mem
  have cg : ContDiff ℝ 1 g := cφ.comp i.ak.contDiff
  have pg : SmoothBoundary.Periodic g :=
    ⟨fun x y => congrArg φ (by simpa [K,TestFace.map] using i.emb.periodicTorus.torusMap_add_θ (x,y)),
     fun x y => congrArg φ (by simpa [K,TestFace.map] using i.emb.periodicTorus.torusMap_add_φ (x,y))⟩
  have pull (q v) : fderiv ℝ g q v = ⟪gradient φ (K q),fderiv ℝ K q v⟫ := by
    have dk : DifferentiableAt ℝ K q := (i.ak q trivial).differentiableAt
    unfold g
    rw [inner_gradient_left,fderiv_comp q (cφ.differentiable one_ne_zero _) dk]
    rfl
  obtain ⟨σ,_,ori⟩ := normal_orientation i
  have ev (q) : ⟪gradient φ (K q),i.area q • cross (i.N q) (B (K q))⟫ =
      σ * (A q (1,0) * fderiv ℝ g q (0,1) - A q (0,1) * fderiv ℝ g q (1,0)) := by
    rw [real_inner_smul_right,sheet_cycle,← real_inner_smul_right,ori,real_inner_smul_right,
      ← sheet_cycle,sheet_lagrange _ _ _ _ _ rfl,pull,pull]
    rfl
  simp_rw [show i.toTestFace.map = K from rfl,ev]
  rw [integral_const_mul,cell_closed ca pa symm cg pg,mul_zero]

end PlasmaLean.Circular.CoilControl.SmoothBoundary
