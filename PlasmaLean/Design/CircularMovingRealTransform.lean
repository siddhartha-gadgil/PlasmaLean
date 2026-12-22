/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingReal

/-! # Transformation of the inverse metric under triangular relabeling -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric PlasmaLean.Circular.Construction.Flow.Cauchy


open scoped RealInnerProductSpace
variable {K B : Map3} {g : Label} {t x r β : ℝ}

private def gram (U V : Space) : ℝ := ⟪U,U⟫*⟪V,V⟫-⟪U,V⟫^2

private theorem gram_det (K B : Map3) (p : Plane) :
    (induced K B).det p =
      (gram (fderiv ℝ K p (1,0)) (fderiv ℝ K p (0,1)))⁻¹ := by
  simp only [MetricData.det,induced,gram]
  rw [div_mul_div_comm,div_pow,neg_sq,← sq,← sub_div,mul_comm (⟪_,_⟫ : ℝ)]
  suffices ∀ z : ℝ, z/z^2 = z⁻¹ from this _
  intro z
  by_cases h : z = 0
  · simp [h]
  field_simp

theorem real_transform (a : WindingTrace K B t x r β)
    (ak : AnalyticOnNhd ℝ K univ) (ag : AnalyticOnNhd ℝ g univ)
    (right : ∀ q : Plane, a.A (g q,q.2) = q.1)
    (h : MarkedSeed (K ∘ relabel g) (a.X ∘ relabel g) x β) (q : Plane) :
    let p := relabel g q
    let j := fderiv ℝ g q (1,0)
    let u := induced K B
    let v := induced (K ∘ relabel g) (a.X ∘ relabel g)
    j ∈ Icc (1/2) 2 ∧ v.c q = u.c p ∧ v.det q = u.det p / j^2 ∧
    v.e q = u.e p + 2*t ∧ fderiv ℝ h.F q (1,0) = j * fderiv ℝ a.F p (1,0) := by
  intro p j u v
  have d : HasFDerivAt (relabel g)
      ((fderiv ℝ g q).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
    (ag q trivial).differentiableAt.hasFDerivAt.prodMk hasFDerivAt_snd
  have col : fderiv ℝ (relabel g) q (1,0) = j • ((1,0) : Plane) := by
    rw [d.fderiv]; simp [j]
  have inv : j * fderiv ℝ a.A p (1,0) = 1 := by
    have eq := fderiv_comp q (a.aa (relabel g q) trivial).differentiableAt d.differentiableAt
    rw [show a.A ∘ relabel g = Prod.fst from funext right,hasFDerivAt_fst.fderiv] at eq
    have e := DFunLike.congr_fun eq.symm ((1,0) : Plane)
    rw [ContinuousLinearMap.comp_apply,col,map_smul] at e
    exact e
  have bj : j ∈ Icc (1/2) 2 := by
    obtain ⟨b,c⟩ := a.jac p
    have pos : 0 < fderiv ℝ a.A p (1,0) := by linarith
    constructor
    · apply le_of_mul_le_mul_right _ pos; linarith
    · apply le_of_mul_le_mul_right _ pos; linarith
  have pj : 0 < j := lt_of_lt_of_le (by norm_num) bj.1
  let U := fderiv ℝ K p (1,0)
  let V := fderiv ℝ K p (0,1)
  let k := fderiv ℝ g q (0,1)
  have comp := fderiv_comp q (ak (relabel g q) trivial).differentiableAt d.differentiableAt
  have l : fderiv ℝ (K ∘ relabel g) q (1,0) = j • U := by
    rw [comp,ContinuousLinearMap.comp_apply,col,map_smul]
  have m : fderiv ℝ (K ∘ relabel g) q (0,1) = k • U + V := by
    have col' : fderiv ℝ (relabel g) q (0,1) = k • ((1,0) : Plane) + (0,1) := by
      rw [d.fderiv]; simp [k]
    rw [comp,ContinuousLinearMap.comp_apply,col',map_add,map_smul]
  have det : gram (j • U) (k • U + V) = j^2 * gram U V := by
    simp only [gram,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm V U]
    ring
  refine ⟨bj,?_,?_,?_,?_⟩
  · change ⟪_,_⟫ / gram _ _ = ⟪U,U⟫ / gram U V
    dsimp only
    rw [l,m,det,real_inner_smul_right,real_inner_smul_left,← mul_assoc,← sq,
      mul_div_mul_left _ _ (pow_ne_zero 2 pj.ne')]
  · unfold v u
    rw [gram_det,gram_det,l,m,det,mul_inv_rev,div_eq_mul_inv]
  · change ⟪a.X p,a.X p⟫ = ⟪B p,B p⟫ + 2*t
    simpa only [real_inner_self_eq_norm_sq] using a.jump p
  · rw [← h.pot,l,real_inner_smul_right,← a.dual]
    rfl

end Persist
end PlasmaLean.Circular.Construction.Flow
