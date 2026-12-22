/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallSampleShellEndpoints

/-! # A uniform lower derivative bound in a normal collar -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


open Metric

theorem CurvedFace.tube_coercive (i : CurvedFace) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ r : ℝ, |r| < δ → ∀ q ∈ angularCell,
      ∀ v : BoxPoint, ‖v‖ ≤ C * ‖fderiv ℝ i.tube (r,q) v‖ := by
  let S := angularCell ×ˢ sphere (0 : BoxPoint) 1
  have cp : IsCompact S := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_sphere _ _)
  let T := fun p : (ℝ × ℝ) × Plane × BoxPoint =>
    p.1.2 < ‖fderiv ℝ i.tube (p.1.1,p.2.1) p.2.2‖
  have op : IsOpen {p | T p} := isOpen_lt continuous_fst.snd
    ((((i.tube_analytic i.normal_analytic).fderiv.continuous.comp
      (continuous_fst.fst.prodMk continuous_snd.fst)).clm_apply continuous_snd.snd).norm)
  have sub : ({(0,0)} : Set (ℝ × ℝ)) ×ˢ S ⊆ {p | T p} := by
    rintro ⟨p,q,v⟩ ⟨hp,_,hv⟩
    change p = (0,0) at hp
    subst p
    have nv : v ≠ 0 := by
      rintro rfl
      simp at hv
    exact norm_pos_iff.mpr (fun eq => nv (i.tube_imm i.normal_analytic q (eq.trans (map_zero _).symm)))
  obtain ⟨U,V,ou,_,su,sv,inc⟩ := generalized_tube_lemma isCompact_singleton cp op sub
  obtain ⟨d,pd,bd⟩ := Metric.mem_nhds_iff.mp (ou.mem_nhds (su (mem_singleton _)))
  refine ⟨d,(d/2)⁻¹,pd,inv_pos.mpr (half_pos pd),?_⟩
  intro r hr q hq v
  have mem : (r,d/2) ∈ U := bd (by
    rw [mem_ball,Prod.dist_eq]
    simpa [Real.dist_eq,abs_of_pos pd] using max_lt hr (half_lt_self pd))
  by_cases z : v = 0
  · simp [z]
  have hv : ‖v‖⁻¹ • v ∈ sphere (0 : BoxPoint) 1 := by
    rw [mem_sphere,dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) z
  have h : d/2 < ‖fderiv ℝ i.tube (r,q) (‖v‖⁻¹ • v)‖ :=
    inc (show ((r,d/2),q,‖v‖⁻¹ • v) ∈ U ×ˢ V from ⟨mem,sv ⟨hq,hv⟩⟩)
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr z)),
    lt_inv_mul_iff₀ (norm_pos_iff.mpr z),mul_comm] at h
  exact (le_inv_mul_iff₀ (half_pos pd)).mpr h.le

end PlasmaLean.Circular.Construction.Flow.Persist
