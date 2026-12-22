/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallShellEndpoints

/-! # Local inverse and angular derivative of a normal tube -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist






open Filter Topology

theorem CurvedFace.tube_inverse (i : CurvedFace) (q : Plane) :
    ∃ D : Space → BoxPoint, AnalyticAt ℝ D (i.toTestFace.map q) ∧
      (∀ᶠ p in 𝓝 ((0:ℝ),q), D (i.tube p) = p) ∧
      (∀ᶠ x in 𝓝 (i.toTestFace.map q), i.tube (D x) = x) ∧
      (ContinuousLinearMap.snd ℝ ℝ Plane).comp
        ((fderiv ℝ D (i.toTestFace.map q)).comp (fderiv ℝ i.toTestFace.map q)) =
          ContinuousLinearMap.id ℝ Plane := by
  let A := (fderiv ℝ i.tube (0,q)).toLinearMap
  have inj : Function.Injective A := i.tube_imm i.normal_analytic q
  have sur : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank cartEquiv.toLinearEquiv.finrank_eq).mp inj
  let L := (LinearEquiv.ofBijective A ⟨inj,sur⟩).toContinuousLinearEquiv
  have an := i.tube_analytic i.normal_analytic (0,q) trivial
  have d : HasStrictFDerivAt i.tube (L : BoxPoint →L[ℝ] Space) (0,q) := an.hasStrictFDerivAt
  let e := d.toOpenPartialHomeomorph i.tube
  let D : Space → BoxPoint := e.symm
  have zero (p : Plane) : i.tube (0,p) = i.toTestFace.map p := by simp [CurvedFace.tube,CurvedFace.ray]
  have a : AnalyticAt ℝ D (i.tube (0,q)) :=
    e.analyticAt_symm' (i := L) d.mem_toOpenPartialHomeomorph_source an d.hasFDerivAt.fderiv
  have left : ∀ᶠ p in 𝓝 ((0:ℝ),q), D (i.tube p) = p := d.eventually_left_inverse
  have right : ∀ᶠ x in 𝓝 (i.tube (0,q)), i.tube (D x) = x := d.eventually_right_inverse
  rw [zero] at a right
  refine ⟨D,a,left,right,?_⟩
  have iden : (fun p => (D (i.toTestFace.map p)).2) =ᶠ[𝓝 q] id := by
    have c : ContinuousAt (fun p : Plane => ((0:ℝ),p)) q := by fun_prop
    filter_upwards [c.eventually left] with p hp
    rw [← zero]
    exact congrArg Prod.snd hp
  have diff := (a.differentiableAt.hasFDerivAt.comp q (i.ak q trivial).differentiableAt.hasFDerivAt).snd
  exact diff.unique ((hasFDerivAt_id q).congr_of_eventuallyEq iden)

end Persist

end PlasmaLean.Circular.Construction.Flow
