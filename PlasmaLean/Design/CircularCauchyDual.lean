/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCauchyGraph

/-! # Tangential compatibility of potential data on a graph -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Cauchy
open Fields

open Filter Topology
open scoped InnerProductSpace

theorem dual_closed {h F : Plane → ℝ} {X : Plane → Space} {x : Plane}
    (ah : AnalyticAt ℝ h x) (af : AnalyticAt ℝ F x) (ax : AnalyticAt ℝ X x)
    (dual : ∀ᶠ y in 𝓝 x, ∀ v, ⟪X y, fderiv ℝ (face h) y v⟫_ℝ = fderiv ℝ F y v) :
    let D := fderiv ℝ X x
    D (1,0) 1 + fderiv ℝ h x (0,1)*D (1,0) 2 = D (0,1) 0 + fderiv ℝ h x (1,0)*D (0,1) 2 := by
  have ak : AnalyticAt ℝ (face h) x := by
    have eq : face h = fun p : Plane => p.1 • (EuclideanSpace.single 0 1 : Space) +
        p.2 • EuclideanSpace.single 1 1 + h p • EuclideanSpace.single 2 1 := by
      funext p
      ext i
      fin_cases i <;> simp [face]
    rw [eq]
    exact ((analyticAt_fst.smul analyticAt_const).add
      (analyticAt_snd.smul analyticAt_const)).add (ah.smul analyticAt_const)
  have dk := ak.fderiv.differentiableAt
  have df := af.fderiv.differentiableAt
  have pair (a b : Plane) :
      ⟪X x,fderiv ℝ (fderiv ℝ (face h)) x a b⟫_ℝ + ⟪fderiv ℝ X x a,fderiv ℝ (face h) x b⟫_ℝ =
        fderiv ℝ (fderiv ℝ F) x a b := by
    have db : DifferentiableAt ℝ (fun _ : Plane => b) x := differentiableAt_const _
    have eq := fderiv_inner_apply ℝ ax.differentiableAt (dk.clm_apply db) a
    have ev : (fun y => ⟪X y,fderiv ℝ (face h) y b⟫_ℝ) =ᶠ[𝓝 x] (fun y => fderiv ℝ F y b) :=
      dual.mono fun _ d => d b
    rw [ev.fderiv_eq] at eq
    simpa [fderiv_clm_apply df db,fderiv_clm_apply dk db] using eq.symm
  have e := pair (1,0) (0,1)
  rw [(ak.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp) (1,0) (0,1),
      (af.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp) (1,0) (0,1)] at e
  have sym := add_left_cancel (e.trans (pair (0,1) (1,0)).symm)
  have c (v : Plane) (i : Fin 3) : fderiv ℝ (face h) x v i =
      fderiv ℝ (fun t => face h t i) x v := by
    have d := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp x
      ak.differentiableAt.hasFDerivAt
    exact congrArg (fun L : Plane →L[ℝ] ℝ => L v) d.fderiv.symm
  have a (v : Plane) : fderiv ℝ (face h) x v 0 = v.1 :=
    (c v 0).trans (DFunLike.congr_fun (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.fderiv v)
  have b (v : Plane) : fderiv ℝ (face h) x v 1 = v.2 :=
    (c v 1).trans (DFunLike.congr_fun (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.fderiv v)
  have d (v : Plane) : fderiv ℝ (face h) x v 2 = fderiv ℝ h x v := c v 2
  simpa [PiLp.inner_apply,Fin.sum_univ_three,a,b,d] using sym

end PlasmaLean.Circular.Construction.Flow.Cauchy
