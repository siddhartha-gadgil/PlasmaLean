/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallNearIdentity
public import PlasmaLean.Design.CircularWallShellEndpoints

/-! # Writing a surface lift as a periodic normal graph -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


theorem CurvedFace.height_lift (i : CurvedFace) {f : Plane → BoxPoint} {d : ℝ}
    (cf : ContDiff ℝ 1 f)
    (per : ∀ p : Plane, (p = (2*π,0) ∨ p = (0,2*π)) → ∀ q, f (q+p) = f q + (0,p))
    (small : ∀ q, (f q).1 ∈ Ioo 0 d)
    (slope : ∀ q, ‖fderiv ℝ (fun x => (f x).1) q‖ < d/2)
    (der : ∀ q, ‖fderiv ℝ (fun x => (f x).2) q - ContinuousLinearMap.id ℝ Plane‖ ≤ 1/2) :
    ∃ b : Label, Height b d ∧ (∀ q, ‖fderiv ℝ b q‖ < d) ∧
      range (i.tube ∘ f) = range (fun q => i.tube (b q,q)) := by
  obtain ⟨e,he,ce⟩ := near_identity cf.snd der
  let b : Label := fun q => (f (e.symm q)).1
  have periodic (p : Plane) (hp : p = (2*π,0) ∨ p = (0,2*π)) :
      Function.Periodic b p := by
    intro q
    have inv : e.symm (q+p) = e.symm q+p := by
      apply e.injective
      rw [e.apply_symm_apply,he,per p hp,Prod.snd_add,← he,e.apply_symm_apply]
    simp [b,inv,per p hp]
  refine ⟨b,⟨cf.fst.comp ce,?_,?_,fun q => small (e.symm q)⟩,?_,?_⟩
  · intro x y
    simpa using periodic (2*π,0) (Or.inl rfl) (x,y)
  · intro x y
    simpa using periodic (0,2*π) (Or.inr rfl) (x,y)
  · intro q
    have de := ce.differentiable one_ne_zero q
    let g := fun x => (f x).2
    have eg : g ∘ e.symm = id := funext fun x => (he _).symm.trans (e.apply_symm_apply x)
    have inv := fderiv_comp q (cf.snd.differentiable one_ne_zero (e.symm q)) de
    rw [eg,fderiv_id] at inv
    have bound : ‖fderiv ℝ e.symm q‖ ≤ 2 := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
      intro v
      let u := fderiv ℝ e.symm q v
      have h := (fderiv ℝ g (e.symm q) - ContinuousLinearMap.id ℝ Plane).le_of_opNorm_le
        (der (e.symm q)) u
      have z : fderiv ℝ g (e.symm q) u = v := DFunLike.congr_fun inv.symm v
      rw [sub_apply,z,ContinuousLinearMap.id_apply,norm_sub_rev] at h
      change ‖u‖ ≤ 2 * ‖v‖
      linarith [norm_le_norm_sub_add u v]
    have db := fderiv_comp q (cf.fst.differentiable one_ne_zero (e.symm q)) de
    change ‖fderiv ℝ ((fun x => (f x).1) ∘ e.symm) q‖ < d
    rw [db]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt ?_
    exact (mul_le_mul_of_nonneg_left bound (norm_nonneg _)).trans_lt
      ((lt_div_iff₀ (by norm_num : (0:ℝ) < 2)).mp (slope _))
  · have eq : (i.tube ∘ f) ∘ e.symm = fun q => i.tube (b q,q) := by
      funext q
      apply congrArg i.tube
      exact Prod.ext rfl ((he _).symm.trans (e.apply_symm_apply q))
    rw [← eq,e.symm.surjective.range_comp]

end PlasmaLean.Circular.Construction.Flow.Persist
