/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJumpEndpoints

/-! # Analytic coordinates of a tangent field on an immersed wall -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open scoped RealInnerProductSpace

theorem wall_components {K Y : Map3} (ak : AnalyticOnNhd ℝ K univ)
    (imm : ∀ z, Function.Injective (fderiv ℝ K z)) (ay : AnalyticOnNhd ℝ Y univ)
    (tan : ∀ z, ∃ v, fderiv ℝ K z v = Y z) :
    ∃ U : Plane → Plane, AnalyticOnNhd ℝ U univ ∧ ∀ z, fderiv ℝ K z (U z) = Y z := by
  let component := fun (F : Label) (z : Plane) => ⟪surfaceGrad K F z,Y z⟫
  have an {F : Label} (hf : AnalyticOnNhd ℝ F univ) :
      AnalyticOnNhd ℝ (component F) univ := by
    intro z hz
    exact ((gradient_analytic ak hf imm z hz).contDiffAt.inner ℝ (ay z hz).contDiffAt).analyticAt
  refine ⟨fun z => (component Prod.fst z,component Prod.snd z),?_,?_⟩
  · intro z hz
    exact (an (F := Prod.fst) (fun _ _ => analyticAt_fst) z hz).prod
      (an (F := Prod.snd) (fun _ _ => analyticAt_snd) z hz)
  intro z
  obtain ⟨v,hv⟩ := tan z
  have id (F : Label) : component F z = fderiv ℝ F z v := by
    unfold component
    rw [← hv]
    exact (surfaceGrad_spec (imm z)).2 v
  dsimp only
  rw [id,id,hasFDerivAt_fst.fderiv,hasFDerivAt_snd.fderiv]
  exact hv

end PlasmaLean.Circular.Construction.Flow.Persist
