/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackMeridian

/-! # Comparing the oriented area element with the canonical cross product -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.SmoothBoundary
open Set Filter Topology Fields MeasureTheory Real
open Forms Construction.Flow
open Construction.Flow.Persist Axis Construction.Flow.PhaseData Fields.QSRank Vacuum
open scoped RealInnerProductSpace Classical
open CurvedFace Design.RationalStellarator

private theorem cross_gram (a b : Space) :
    ‖cross a b‖^2 = ⟪a,a⟫ * ⟪b,b⟫ - ⟪a,b⟫^2 ∧
      ⟪a,cross a b⟫ = 0 ∧ ⟪b,cross a b⟫ = 0 := by
  rw [← real_inner_self_eq_norm_sq]
  refine ⟨?_,?_,?_⟩ <;> simp [EuclideanSpace.real_norm_sq_eq,cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three] <;> ring

theorem normal_orientation (i : CurvedFace) :
    ∃ σ : ℝ, σ ≠ 0 ∧ ∀ q, i.area q • i.N q = σ •
      cross (fderiv ℝ i.toTestFace.map q (1,0)) (fderiv ℝ i.toTestFace.map q (0,1)) := by
  let D := fderiv ℝ i.toTestFace.map
  let A := fun q => cross (D q (1,0)) (D q (0,1))
  have area (q) : i.area q = ‖A q‖ := by
    dsimp only [CurvedFace.area,faceJac]
    rw [← (cross_gram _ _).1, Real.sqrt_sq (norm_nonneg _)]
  have nz (q) : ‖A q‖ ≠ 0 := by rw [← area]; exact (jac_positive i.toClockFace q).ne'
  let n := fun q => ‖A q‖⁻¹ • A q
  have unit (q) : ‖n q‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (norm_ne_zero_iff.mp (nz q))
  have normal (q v) : ⟪D q v,n q⟫ = 0 := by
    have e : D q v = v.1 • D q (1,0) + v.2 • D q (0,1) := by
      rw [← map_smul,← map_smul,← map_add]
      simp
    unfold n
    rw [real_inner_smul_right,e,inner_add_left,real_inner_smul_left,real_inner_smul_left]
    simp [A,(cross_gram _ _).2.1,(cross_gram _ _).2.2]
  have sg (q) := normal_sign (i.emb.immersion q) (i.unit q) (unit q) (i.normal q) (normal q)
  have cd : Continuous D := i.ak.fderiv.continuous
  have ca : Continuous A :=
    (crossBilinear.continuous.comp (cd.clm_apply (continuous_const (y := ((1,0):Construction.Plane))))).clm_apply
      (cd.clm_apply continuous_const)
  have cn : Continuous n := (ca.norm.inv₀ nz).smul ca
  let s := fun q => ⟪i.N q,n q⟫
  have e (q) : ⟪n q,n q⟫ = 1 := by rw [real_inner_self_eq_norm_sq,unit,one_pow]
  have sn (q) : s q ≠ 0 := by
    unfold s
    rcases sg q with h|h <;> simp only [h,inner_neg_left,e] <;> norm_num
  have signs : (∀ q, 0 < s q) ∨ (∀ q, s q < 0) := by
    by_contra bad
    push Not at bad
    obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := bad
    obtain ⟨r,_,hr⟩ := isPreconnected_univ.intermediate_value (mem_univ p) (mem_univ q)
      (show Continuous s from i.cn.inner cn).continuousOn ⟨hp,hq⟩
    exact sn r hr
  rcases signs with pos|neg
  · refine ⟨1,one_ne_zero,fun q => ?_⟩
    have h := (sg q).resolve_right (fun h => by have := pos q; simp only [s,h,inner_neg_left,e] at this; norm_num at this)
    rw [h,area,one_smul]
    exact smul_inv_smul₀ (nz q) _
  · refine ⟨-1,neg_ne_zero.mpr one_ne_zero,fun q => ?_⟩
    have h := (sg q).resolve_left (fun h => by have := neg q; simp only [s,h,e] at this; norm_num at this)
    rw [h,area,neg_one_smul,smul_neg]
    exact congrArg Neg.neg (smul_inv_smul₀ (nz q) _)

end PlasmaLean.Circular.CoilControl.SmoothBoundary
