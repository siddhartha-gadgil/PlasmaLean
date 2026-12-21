/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularUniformCollarDefs
public import PlasmaLean.Design.CircularUniformCauchyMap

/-! # Uniform vacuum extensions in fixed analytic surface coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Cauchy

open Metric

variable {ι : Type*} {K : Plane → Space} {X : ι → Plane → Space}
  {F : ι → Plane → ℝ} {x : Plane}

def CompatibleFamily (K : Plane → Space) (X : ι → Plane → Space)
    (F : ι → Plane → ℝ) (x : Plane) :=
  ∀ᶠ y in 𝓝 x, ∀ i, AnalyticAt ℝ (F i) y ∧ AnalyticAt ℝ (X i) y ∧ DualAt K (X i) (F i) y

theorem uniform_projected (ak : AnalyticAt ℝ K x) (hf : UniformData X x)
    (compat : CompatibleFamily K X F x)
    (inj : Function.Injective (fun v => horizontal (fderiv ℝ K x v))) :
    UniformExtends K X x := by
  let g := horizontal ∘ K
  have ag : AnalyticAt ℝ g x := (horizontal.analyticAt _).comp ak
  have dg : Function.Injective (fderiv ℝ g x) := by
    unfold g
    rw [fderiv_comp _ horizontal.differentiableAt ak.differentiableAt,horizontal.fderiv]
    exact inj
  obtain ⟨u,au,eq,right,left⟩ := plane_inverse ag dg
  let h := fun z => K (u z) 2
  have ah : AnalyticAt ℝ h (g x) :=
    ((EuclideanSpace.proj 2 : Space →L[ℝ] ℝ).analyticAt _).comp (ak.comp_of_eq au eq)
  have same : face h =ᶠ[𝓝 (g x)] K ∘ u := by
    filter_upwards [right] with z hz
    have a : K (u z) 0 = z.1 := congrArg Prod.fst hz
    have b : K (u z) 1 = z.2 := congrArg Prod.snd hz
    ext i
    fin_cases i <;> simp [face,h,a,b]
  have tu : Tendsto u (𝓝 (g x)) (𝓝 x) := by
    simpa only [eq] using au.continuousAt.tendsto
  have du : CompatibleFamily (face h) (fun i => X i ∘ u) (fun i => F i ∘ u) (g x) := by
    unfold CompatibleFamily at *
    filter_upwards [same.eventuallyEq_nhds,tu.eventually compat,tu.eventually ak.eventually_analyticAt,
      au.eventually_analyticAt] with z a d k v i
    obtain ⟨f,w,e⟩ := d i
    refine ⟨f.comp v,w.comp v,?_⟩
    unfold DualAt
    rw [a.fderiv_eq]
    exact e.comp k.differentiableAt f.differentiableAt v.differentiableAt
  have hf' : UniformData X (u (g x)) := by rw [eq]; exact hf
  obtain ⟨Ω,B,D,op,mem,vac,bd,val⟩ := uniform_graph ah (hf'.precomp au) (F := fun i => F i ∘ u) du
  rw [same.eq_of_nhds,Function.comp_apply,eq] at mem
  refine ⟨Ω,B,D,op,mem,vac,bd,?_⟩
  filter_upwards [left,ag.continuousAt.eventually val,ag.continuousAt.eventually same]
    with y l b a i
  simpa only [a,Function.comp_apply,l] using b i

theorem uniform_immersed (ak : AnalyticAt ℝ K x) (hf : UniformData X x)
    (compat : CompatibleFamily K X F x)
    (inj : Function.Injective (fderiv ℝ K x)) : UniformExtends K X x := by
  obtain ⟨e,he⟩ := choose_axes _ inj
  let L := e.toContinuousLinearEquiv.toContinuousLinearMap
  have eq (y : Plane) (dy : DifferentiableAt ℝ K y) :
      fderiv ℝ (L ∘ K) y = L.comp (fderiv ℝ K y) :=
    (L.hasFDerivAt.comp y dy.hasFDerivAt).fderiv
  have rot : CompatibleFamily (L ∘ K) (fun i => L ∘ X i) F x := by
    unfold CompatibleFamily at *
    filter_upwards [compat,ak.eventually_analyticAt] with y d a i
    obtain ⟨f,w,b⟩ := d i
    refine ⟨f,(L.analyticAt _).comp w,?_⟩
    intro v
    rw [eq _ a.differentiableAt]
    exact (e.inner_map_map (X i y) (fderiv ℝ K y v)).trans (b v)
  obtain ⟨Ω,B,D,op,m,v,bd,val⟩ := uniform_projected ((L.analyticAt _).comp ak)
    (hf.rotate L) rot (by rw [eq _ ak.differentiableAt]; exact he)
  refine ⟨e ⁻¹' Ω,fun i z => e.symm (B i (e z)),D,op.preimage e.continuous,m,
    fun i => rotate_vacuum e (v i),?_,?_⟩
  · intro p hp i
    refine ⟨by rw [e.symm.norm_map]; exact (bd _ hp i).1,?_⟩
    let R : Space →L[ℝ] Space := e.symm.toContinuousLinearEquiv
    have db := ((v i).contDiffOn.contDiffAt (op.mem_nhds hp)).differentiableAt (by norm_num)
    have d : fderiv ℝ (fun y => e.symm (B i (e y))) p =
        R.comp ((fderiv ℝ (B i) (e p)).comp L) :=
      (R.hasFDerivAt.comp p (db.hasFDerivAt.comp p L.hasFDerivAt)).fderiv
    rw [d]
    have b := (bd (e p) hp i).2
    apply ContinuousLinearMap.opNorm_le_bound _ (le_trans (norm_nonneg _) b)
    intro w
    change ‖e.symm (fderiv ℝ (B i) (e p) (e w))‖ ≤ D * ‖w‖
    rw [e.symm.norm_map]
    exact ((fderiv ℝ (B i) (e p)).le_opNorm (e w)).trans
      (by rw [e.norm_map]; exact mul_le_mul_of_nonneg_right b (norm_nonneg _))
  filter_upwards [val] with y h i
  exact (congrArg e.symm (h i)).trans (e.symm_apply_apply _)

end Cauchy

end PlasmaLean.Circular.Construction.Flow
