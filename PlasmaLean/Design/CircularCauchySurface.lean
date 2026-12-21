/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCauchyInverse

/-! # Vacuum extension across a surface transverse to the third axis -/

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

variable {K X : Plane → Space} {F : Plane → ℝ} {x : Plane}

def Extends (K X : Plane → Space) (x : Plane) :=
  ∃ (Ω : Set Space) (B : Space → Space), K x ∈ Ω ∧ VacuumField Ω B ∧
    ∀ᶠ y in 𝓝 x, B (K y) = X y

theorem projected_extension (ak : AnalyticAt ℝ K x) (ax : AnalyticAt ℝ X x)
    (af : AnalyticAt ℝ F x) (dual : ∀ᶠ y in 𝓝 x, DualAt K X F y)
    (inj : Function.Injective (fun v => horizontal (fderiv ℝ K x v))) :
    Extends K X x := by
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
  have du : ∀ᶠ z in 𝓝 (g x), DualAt (face h) (X ∘ u) (F ∘ u) z := by
    filter_upwards [same.eventuallyEq_nhds,tu.eventually dual,tu.eventually ak.eventually_analyticAt,
      tu.eventually af.eventually_analyticAt,au.eventually_analyticAt] with z a d k f v
    unfold DualAt
    rw [a.fderiv_eq]
    exact d.comp k.differentiableAt f.differentiableAt v.differentiableAt
  obtain ⟨Ω,B,mem,vac,val⟩ :=
    graph_extension ah (af.comp_of_eq au eq) (ax.comp_of_eq au eq) du
  rw [same.eq_of_nhds,Function.comp_apply,eq] at mem
  refine ⟨Ω,B,mem,vac,?_⟩
  filter_upwards [left,ag.continuousAt.eventually val,ag.continuousAt.eventually same]
    with y l b a
  simpa only [a,Function.comp_apply,l] using b

end Cauchy

end PlasmaLean.Circular.Construction.Flow
