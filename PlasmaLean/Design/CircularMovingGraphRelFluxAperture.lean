/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFluxContinuous
public import PlasmaLean.Design.CircularMovingGraphRelFluxBalance

/-! # Integrating continuous functions over a bounded volume and solid angle -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Grey


open Bath
namespace Aperture

/-- The product order makes the volume integral of the angular mean
the default. -/
abbrev Domain := Space × Direction

def law (D : Set Space) := (volume.restrict D).prod isotropic

variable {D : Set Space} {f : Domain → ℝ} {g : ℝ → Domain → ℝ}

theorem on_closure (D : Set Space) :
    (law D).restrict (closure D ×ˢ univ) = law D := by
  unfold law
  rw [← Measure.prod_restrict,Measure.restrict_univ,Measure.restrict_restrict isClosed_closure.measurableSet,
    inter_eq_right.mpr subset_closure]

theorem integrable (b : Bornology.IsBounded D) (c : Continuous f) :
    Integrable f (law D) := by
  have e := c.continuousOn.integrableOn_compact (μ:=(volume.restrict D).prod isotropic)
    (b.isCompact_closure.prod isCompact_univ)
  change Integrable f ((law D).restrict (closure D ×ˢ univ)) at e
  rwa [on_closure] at e

theorem pair (b : Bornology.IsBounded D) (c : Continuous f) :
    (∫ x, f x ∂law D) = ∫ z in D, ∫ n, f (z,n) ∂isotropic :=
  integral_prod f (integrable b c)

theorem reverse (b : Bornology.IsBounded D) (c : Continuous f) :
    (∫ x, f x ∂law D) = ∫ n, (∫ z in D, f (z,n)) ∂isotropic := by
  rw [pair b c]
  exact integral_integral_swap (f:=fun z n => f (z,n)) (integrable b c)

theorem total (b : Bornology.IsBounded D) (c : Continuous (Function.uncurry g)) :
    Continuous (fun h => ∫ x, g h x ∂law D) := by
  have e := continuous_parametric_integral_of_continuous
    (μ:=(volume.restrict D).prod isotropic) c (b.isCompact_closure.prod isCompact_univ)
  change Continuous (fun h => ∫ x, g h x ∂(law D).restrict (closure D ×ˢ univ)) at e
  rwa [on_closure] at e

end Aperture

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
