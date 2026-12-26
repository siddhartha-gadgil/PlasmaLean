/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTraceEquilibrium

/-! # Uniform ellipticity of the proposed diagonal pressure symbol -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields MeasureTheory Vacuum Axis Fields.QSRank
open CoilControl SmoothBoundary PhaseData
open scoped RealInnerProductSpace



namespace CurvedFace
open Metric

def symbolNumerator (i : CurvedFace) (q : AnglePoint) (v : Space) :=
  ⟪v,i.X (i.toTestFace.map q)⟫^2 + ⟪v,i.Y (i.toTestFace.map q)⟫^2

theorem symbol_pos (i : CurvedFace) (q : AnglePoint) {v : Space}
    (tan : ⟪v,i.N q⟫ = 0) (nv : v ≠ 0) : 0 < i.symbolNumerator q v := by
  obtain ⟨w,hw⟩ := SmoothBoundary.tangent_of_normal_zero i q tan
  let p := (innerSL ℝ v).comp (fderiv ℝ i.toTestFace.map q)
  have np : p ≠ 0 := by
    intro e
    have h : ⟪v,fderiv ℝ i.toTestFace.map q w⟫ = 0 := DFunLike.congr_fun e w
    rw [hw] at h
    exact (real_inner_self_pos.mpr nv).ne' h
  obtain ⟨c,pc,lower⟩ := i.frame.choose_spec.choose_spec.2.2.2.2.2.2
    {q} isCompact_singleton
  have h : 0 < |p (i.U q)| + |p (i.V q)| :=
    (mul_pos pc (norm_pos_iff.mpr np)).trans_le (lower q (mem_singleton q) p)
  simp only [p,ContinuousLinearMap.comp_apply,i.components.1,i.components.2,innerSL_apply_apply] at h
  unfold symbolNumerator
  by_cases e : ⟪v,i.X (i.toTestFace.map q)⟫ = 0
  · rw [e,abs_zero,zero_add] at h
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (abs_pos.mp h))
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero e) (sq_nonneg _)

theorem symbol_bound (i : CurvedFace) {C : Set AnglePoint} (cp : IsCompact C) :
    ∃ c : ℝ, 0 < c ∧ ∀ q ∈ C, ∀ v : Space, ⟪v,i.N q⟫ = 0 →
      c*‖v‖ ≤ i.symbolNumerator q v / ‖v‖ := by
  let S := C ×ˢ sphere (0 : Space) 1 ∩ {x | ⟪x.2,i.N x.1⟫ = 0}
  have cs : IsCompact S := (cp.prod (isCompact_sphere _ _)).inter_right
    (isClosed_eq (continuous_snd.inner (i.cn.comp continuous_fst)) continuous_const)
  let f := fun x : AnglePoint × Space => i.symbolNumerator x.1 x.2
  have cf : Continuous f :=
    ((continuous_snd.inner (i.ax.continuous.comp continuous_fst)).pow 2).add
      ((continuous_snd.inner (i.ay.continuous.comp continuous_fst)).pow 2)
  have ex : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ S, c ≤ f x := by
    by_cases ne : S.Nonempty
    · obtain ⟨x,hx,m⟩ := cs.exists_isMinOn ne cf.continuousOn
      have nv : ‖x.2‖ = 1 := by simpa [mem_sphere] using hx.1.2
      exact ⟨_,i.symbol_pos x.1 hx.2 (norm_ne_zero_iff.mp (by rw [nv]; exact one_ne_zero)),fun _ h => m h⟩
    exact ⟨1,one_pos,fun x hx => (ne ⟨x,hx⟩).elim⟩
  obtain ⟨c,pc,b⟩ := ex
  refine ⟨c,pc,?_⟩
  intro q hq v tan
  by_cases z : v = 0
  · simp [z]
  have pv := norm_pos_iff.mpr z
  have sv : (q,‖v‖⁻¹ • v) ∈ S := by
    refine ⟨⟨hq,?_⟩,?_⟩
    · rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pv),inv_mul_cancel₀ pv.ne']
    · simp only [mem_ofPred_eq,real_inner_smul_left,tan,mul_zero]
  have h := b _ sv
  simp only [f,symbolNumerator,real_inner_smul_left] at h
  unfold symbolNumerator
  field_simp at h ⊢
  nlinarith

end CurvedFace
end PlasmaLean.Circular.Construction.Flow.Persist
