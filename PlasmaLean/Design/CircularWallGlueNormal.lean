/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallReadable
public import PlasmaLean.Design.CircularWallTubeUnique

/-! # Gluing local normal coordinates by uniform injectivity -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

namespace CurvedFace
variable (i : CurvedFace)

theorem glue_normal {a d : ℝ} {Y : Plane → Space} (cy : ContDiff ℝ 1 Y)
    (inj : ∀ q : Plane, InjOn i.tube (ball ((0:ℝ),q) a))
    (ready : ∀ q, i.readable a d q (Y q - i.toTestFace.map q,
      fderiv ℝ Y q - fderiv ℝ i.toTestFace.map q)) :
    ∃ f : Plane → BoxPoint, ContDiff ℝ 1 f ∧ i.tube ∘ f = Y ∧
      (∀ q, dist (f q) (0,q) < a) ∧ (∀ q, |(f q).1| < d) ∧
      (∀ q, ‖fderiv ℝ (fun x => (f x).1) q‖ < d/2) ∧
      ∀ q, ‖fderiv ℝ (fun x => (f x).2) q - ContinuousLinearMap.id ℝ Plane‖ ≤ 1/2 := by
  simp only [readable,add_sub_cancel] at ready
  choose D an inv close low slope small using ready
  let f := fun q => D q (Y q)
  have eq (q) : i.tube (f q) = Y q := (inv q).self_of_nhds
  have loc (q) : f =ᶠ[𝓝 q] D q ∘ Y := by
    have c := (an q).continuousAt.comp (cy.continuous.continuousAt (x := q))
    have p : ContinuousAt (fun u : Plane => ((0:ℝ),u)) q := by fun_prop
    have near : ∀ᶠ u in 𝓝 q, dist (D q (Y u)) (0,u) < a :=
      (c.dist p).eventually (gt_mem_nhds (close q))
    filter_upwards [near,cy.continuous.continuousAt.eventually (inv q)] with u hu he
    exact inj u (mem_ball.mpr (close u)) (mem_ball.mpr hu) ((eq u).trans he.symm)
  refine ⟨f,contDiff_iff_contDiffAt.mpr fun q => ((an q).contDiffAt.comp q cy.contDiffAt).congr_of_eventuallyEq (loc q),
    funext eq,close,low,?_,fun q => ?_⟩
  · intro q
    have h := ((an q).differentiableAt.hasFDerivAt.comp q
      (cy.differentiable one_ne_zero q).hasFDerivAt).fst
    have e : (fun x => (f x).1) =ᶠ[𝓝 q] fun x => (D q (Y x)).1 :=
      (loc q).mono fun _ hu => congrArg Prod.fst hu
    rw [(h.congr_of_eventuallyEq e).fderiv]
    exact slope q
  have h := ((an q).differentiableAt.hasFDerivAt.comp q
    (cy.differentiable one_ne_zero q).hasFDerivAt).snd
  have e : (fun x => (f x).2) =ᶠ[𝓝 q] fun x => (D q (Y x)).2 :=
    (loc q).mono fun _ hu => congrArg Prod.snd hu
  rw [(h.congr_of_eventuallyEq e).fderiv]
  exact (small q).le

end CurvedFace

end Persist

end PlasmaLean.Circular.Construction.Flow
