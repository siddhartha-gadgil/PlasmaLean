/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCauchySurface
public import PlasmaLean.Design.CircularCauchyRotation
public import PlasmaLean.Design.CircularCauchyAxes

/-! # Vacuum continuation from an analytic immersed surface -/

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

theorem immersed_extension (ak : AnalyticAt ℝ K x) (ax : AnalyticAt ℝ X x)
    (af : AnalyticAt ℝ F x) (dual : ∀ᶠ y in 𝓝 x, DualAt K X F y)
    (inj : Function.Injective (fderiv ℝ K x)) : Extends K X x := by
  obtain ⟨e,he⟩ := choose_axes _ inj
  let L := e.toContinuousLinearEquiv.toContinuousLinearMap
  have eq (y : Plane) (dy : DifferentiableAt ℝ K y) :
      fderiv ℝ (L ∘ K) y = L.comp (fderiv ℝ K y) :=
    (L.hasFDerivAt.comp y dy.hasFDerivAt).fderiv
  have rot : ∀ᶠ y in 𝓝 x, DualAt (L ∘ K) (L ∘ X) F y := by
    filter_upwards [dual,ak.eventually_analyticAt] with y d a
    intro v
    rw [eq _ a.differentiableAt]
    exact (e.inner_map_map (X y) (fderiv ℝ K y v)).trans (d v)
  obtain ⟨Ω,B,m,v,val⟩ := projected_extension ((L.analyticAt _).comp ak)
    ((L.analyticAt _).comp ax) af rot (by rw [eq _ ak.differentiableAt]; exact he)
  refine ⟨_,_,m,rotate_vacuum e v,?_⟩
  filter_upwards [val] with y h
  exact (congrArg e.symm h).trans (e.symm_apply_apply _)

theorem trace_extension {B : Map3} {t ω r : ℝ} (a : AnalyticTrace K B t ω r)
    (ak : AnalyticOnNhd ℝ K univ) (imm : ∀ y, Function.Injective (fderiv ℝ K y)) :
    ∀ y, Extends K a.X y :=
  fun y => immersed_extension (ak y trivial) (a.ax y trivial) (a.af y trivial)
    (Eventually.of_forall a.dual) (imm y)

end Cauchy

end PlasmaLean.Circular.Construction.Flow
