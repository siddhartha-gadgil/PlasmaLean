/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastChargedSource

/-! # Charged gain commutes with the phase projection -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular

namespace Charged
open MaxwellGroup Discrepancy.Comparison Discrepancy.Exterior
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {r r' : Fin 6 → ℝ → ℝ}
    {h : ∀ i, Measurable (r i)} {h' : ∀ i, Measurable (r' i)}
    {pm : ∀ i, 0 < m i} {κ : MaxwellGroup.Kernel} {p : 0 ≤ T} {D H : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : MaxwellGroup.History T} {f : ℝ → Total}
variable {χ : Weight} {L K η s : ℝ}

def Independent (G : ℝ → Cell → Cell) :=
  ∀ {x y : Cell}, (∀ᵐ p ∂Species.μ, p.1 ≠ 5 → x p = y p) →
    ∀ t : ℝ, ∀ᵐ p ∂Species.μ, p.1 ≠ 5 → G t x p = G t y p

theorem Independent.spatial (d : Independent G)
    (a : Source q T ρ M N P G) (b : Source q T ρ M N P (trim G)) (t : ℝ) (X : Total) :
    b.spatial t (erase X) = erase (a.spatial t X) := by
  apply Lp.ext
  refine EventuallyEq.trans ?_ (erase_ae (a.spatial t X)).symm
  have l := (Lp.stronglyMeasurable (b.spatial t (erase X))).measurable
  have j := (Lp.stronglyMeasurable (a.spatial t X)).measurable.indicator
    (Mild.measurable_marked slots)
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun l j)).mpr
  filter_upwards [Measure.ae_ae_of_ae_prod (erase_eq X),
    RelFiber.curry_ae ENNReal.one_ne_top (erase X),RelFiber.curry_ae ENNReal.one_ne_top X,
    RelFiber.lift_ae ENNReal.one_ne_top b.joint b.lip b.zero t (erase X),
    RelFiber.lift_ae ENNReal.one_ne_top a.joint a.lip a.zero t X] with z e j k r w
  have o : ∀ᵐ p ∂Species.μ, p.1 ≠ 5 → atPoint (erase X) z p = atPoint X z p := by
    filter_upwards [e,j,k] with p i m q f
    rw [ite_eq_right f] at i
    exact m.trans (i.trans q.symm)
  filter_upwards [r,w,project_ae (G t (atPoint (erase X) z)),d o t] with y i j k q
  change project (G t (atPoint (erase X) z)) y = b.spatial t (erase X) (z,y) at i
  change G t (atPoint X z) y = a.spatial t X (z,y) at j
  rw [← i,k]
  by_cases u : y.1 ≠ 5
  · rw [indicator_of_mem (show y ∈ keep from u),
      indicator_of_mem (show (z,y) ∈ Mild.marked slots from u),q u,j]
  rw [indicator_of_notMem (show y ∉ keep from u),
    indicator_of_notMem (show (z,y) ∉ Mild.marked slots from u)]

theorem Independent.collision (d : Independent G)
    (a : Source q T ρ M N P G) (b : Source q T ρ M N P (trim G)) (t : ℝ) (X : Total) :
    Angular.collision b t (erase X) =ᵐ[ν]
      (Mild.marked slots).indicator (Angular.collision a t X) := by
  unfold Angular.collision
  rw [d.spatial a b,← map_smul,← map_sub]
  exact erase_ae _

end Charged

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
