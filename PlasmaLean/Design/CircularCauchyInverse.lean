/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCauchyExtension

/-! # Local analytic inverse for a transverse surface projection -/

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

theorem plane_inverse {g : Plane → Plane} {x : Plane} (ag : AnalyticAt ℝ g x)
    (inj : Function.Injective (fderiv ℝ g x)) :
    ∃ u : Plane → Plane, AnalyticAt ℝ u (g x) ∧ u (g x) = x ∧
      (∀ᶠ z in 𝓝 (g x), g (u z) = z) ∧ ∀ᶠ y in 𝓝 x, u (g y) = y := by
  let D := (fderiv ℝ g x).toLinearMap
  let i := (LinearEquiv.ofBijective D
    ⟨inj,(LinearMap.injective_iff_surjective (f := D)).mp inj⟩).toContinuousLinearEquiv
  have d : HasStrictFDerivAt g (i : Plane →L[ℝ] Plane) x := ag.hasStrictFDerivAt
  let e := d.toOpenPartialHomeomorph g
  exact ⟨e.symm,e.analyticAt_symm' (i := i) d.mem_toOpenPartialHomeomorph_source ag
    d.hasFDerivAt.fderiv,d.localInverse_apply_image,d.eventually_right_inverse,d.eventually_left_inverse⟩

open scoped InnerProductSpace

def DualAt (K X : Plane → Space) (F : Plane → ℝ) (x : Plane) :=
  ∀ v, ⟪X x,fderiv ℝ K x v⟫_ℝ = fderiv ℝ F x v

theorem DualAt.comp {K X : Plane → Space} {F : Plane → ℝ} {u : Plane → Plane}
    {y : Plane} (d : DualAt K X F (u y)) (dk : DifferentiableAt ℝ K (u y))
    (df : DifferentiableAt ℝ F (u y)) (du : DifferentiableAt ℝ u y) :
    DualAt (K ∘ u) (X ∘ u) (F ∘ u) y := by
  intro v
  rw [fderiv_comp _ dk du,fderiv_comp _ df du]
  exact d _

end Cauchy

end PlasmaLean.Circular.Construction.Flow
