/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCauchyLift
public import PlasmaLean.Design.CircularCauchyColumn

/-! # Extending analytic vector and matrix data to complex coordinates -/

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

theorem lift_vector {f : Plane → Space} {x : Plane} (h : AnalyticAt ℝ f x) :
    ∃ F : Angles → Vector3, AnalyticAt ℂ F (embedPoint x) ∧
      ∀ᶠ y in 𝓝 x, F (embedPoint y) = liftVector (f y) := by
  have e (i : Fin 3) := lift_scalar (((EuclideanSpace.proj i).analyticAt _).comp h)
  choose F a b using e
  refine ⟨fun z i => F i z,AnalyticAt.pi a,?_⟩
  filter_upwards [eventually_all.mpr b] with y hy
  exact funext (hy)

theorem lift_matrix {B : Plane → Space →L[ℝ] Space} {x : Plane}
    (h : AnalyticAt ℝ B x) :
    ∃ G : Angles → Vector3 →L[ℂ] Vector3, AnalyticAt ℂ G (embedPoint x) ∧
      ∀ᶠ y in 𝓝 x, ∀ v, project (G (embedPoint y) v) = B y (project v) := by
  have e (i : Fin 3) := lift_vector
    (((ContinuousLinearMap.apply ℝ Space (EuclideanSpace.single i 1)).analyticAt _).comp h)
  choose F a b using e
  let col (i : Fin 3) := ContinuousLinearMap.smulRightL ℂ ℂ ℂ Vector3 Vector3
    (ContinuousLinearMap.proj i)
  refine ⟨fun z => ∑ i, col i (F i z),?_,?_⟩
  · simp only [Fin.sum_univ_three]
    exact ((((col 0).analyticAt _).comp (a 0)).add
      (((col 1).analyticAt _).comp (a 1))).add (((col 2).analyticAt _).comp (a 2))
  · filter_upwards [eventually_all.mpr b] with y hy
    intro v
    rw [sum_apply,map_sum,← column_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hy i]
    exact project_smul _ _

end Cauchy

end PlasmaLean.Circular.Construction.Flow
