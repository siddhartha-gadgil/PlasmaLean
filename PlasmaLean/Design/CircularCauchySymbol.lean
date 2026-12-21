/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCauchyMatrix

/-! # Lifting a two-variable linear differential operator -/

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

abbrev Coefficient := Plane → Space →L[ℝ] Space

abbrev SymbolMap := Angles → (Angles →L[ℂ] Vector3) →L[ℂ] Vector3

def direction (v : Angles) :=
  (ContinuousLinearMap.compL ℂ (Angles →L[ℂ] Vector3) Vector3 Vector3).flip
    (ContinuousLinearMap.apply ℂ Vector3 v)

theorem direction_apply (v : Angles) (G : Vector3 →L[ℂ] Vector3) (D : Angles →L[ℂ] Vector3) :
    direction v G D = G (D v) := rfl

theorem compose_an {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {z : E} {f : E → F} (L : F →L[ℂ] G) (h : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun w => L (f w)) z := (L.analyticAt _).comp h

theorem direction_an {z : Angles} {G : Angles → Vector3 →L[ℂ] Vector3} (v : Angles)
    (h : AnalyticAt ℂ G z) : AnalyticAt ℂ (fun w => direction v (G w)) z :=
  compose_an (F := Vector3 →L[ℂ] Vector3) (G := (Angles →L[ℂ] Vector3) →L[ℂ] Vector3) (direction v) h

theorem lift_symbol {B C : Coefficient} {x : Plane}
    (hb : AnalyticAt ℝ B x) (hc : AnalyticAt ℝ C x) :
    ∃ A : SymbolMap, AnalyticAt ℂ A (embedPoint x) ∧
      ∀ᶠ y in 𝓝 x, ∀ D : Angles →L[ℂ] Vector3,
        project (A (embedPoint y) D) = B y (project (D (1,0))) + C y (project (D (0,1))) := by
  obtain ⟨G,a,b⟩ := lift_matrix hb
  obtain ⟨H,c,d⟩ := lift_matrix hc
  refine ⟨fun z => direction (1,0) (G z) + direction (0,1) (H z),
    (direction_an (1,0) a).add (direction_an (0,1) c),?_⟩
  filter_upwards [b,d] with y g h
  intro D
  rw [add_apply,direction_apply,direction_apply,map_add,g,h]

end Cauchy

end PlasmaLean.Circular.Construction.Flow
