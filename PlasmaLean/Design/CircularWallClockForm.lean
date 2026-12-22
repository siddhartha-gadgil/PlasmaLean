/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallFluxShellEndpoints

/-! # A closed test for the second angular coordinate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


theorem CurvedFace.clock_form (i : CurvedFace) {f g : Space → ℝ}
    (cf : ContDiff ℝ 2 f) (cg : ContDiff ℝ 2 g)
    (hf : ∀ q, f (i.toTestFace.map q) = cos q.2)
    (hg : ∀ q, g (i.toTestFace.map q) = sin q.2) :
    ∃ F : Space → Space, ClosedTest (range i.toTestFace.map) F ∧
      ∀ q v, inner ℝ (fderiv ℝ i.toTestFace.map q v) (F (i.toTestFace.map q)) = v.2 := by
  refine ⟨angularField f g,angular_closed cf cg ?_,?_⟩
  · rintro _ ⟨q,rfl⟩
    rw [hf,hg,cos_sq_add_sin_sq]
    exact one_pos
  intro q v
  have dk : HasFDerivAt i.toTestFace.map (fderiv ℝ i.toTestFace.map q) q := (i.ak q trivial).differentiableAt.hasFDerivAt
  have df := (cf.differentiable (by norm_num) _).hasFDerivAt.comp q dk
  have dg := (cg.differentiable (by norm_num) _).hasFDerivAt.comp q dk
  have ds : HasFDerivAt (fun p : Plane => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    hasFDerivAt_snd
  rw [show f ∘ i.toTestFace.map = (fun p => cos p.2) from funext hf] at df
  rw [show g ∘ i.toTestFace.map = (fun p => sin p.2) from funext hg] at dg
  have a := DFunLike.congr_fun (df.unique ds.cos) v
  have b := DFunLike.congr_fun (dg.unique ds.sin) v
  simp only [ContinuousLinearMap.comp_apply,smul_apply,
    show (ContinuousLinearMap.snd ℝ ℝ ℝ) v = v.2 from rfl,smul_eq_mul] at a b
  rw [real_inner_comm]
  simp only [angularField,real_inner_smul_left,inner_sub_left,inner_gradient_left,hf,hg,a,b,
    cos_sq_add_sin_sq,inv_one,one_mul]
  linear_combination v.2 * cos_sq_add_sin_sq q.2

end PlasmaLean.Circular.Construction.Flow.Persist
