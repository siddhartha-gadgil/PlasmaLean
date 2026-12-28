/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingDuration

/-! # Continuous input weights and a comparison principle on the actual chamber -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {P Q : Measure (State × State)}

variable {w : State → ℝ} {u : Transition.Jet State}
variable (p : Transition.Slab (tests y i) (incoming D y i r s) (outgoing D y i r s)
  (occupied D y i r s) P Q)
include p

/-- Conditional identities apply to continuous initial multipliers with no
global boundedness requirement, by restriction to the device chamber. -/
theorem continuous_test (d : Regular D) (l : r ≤ s) (h : u ∈ tests y i) (a : Continuous w) :
    (∫ z, w z.1 * u.1 z.2 ∂P) - (∫ z, w z * u.1 z ∂incoming D y i r s) =
      ∫ z, w z.1 * u.2.1 z.2 ∂Q := by
  let K := chamber D y i r s
  have c : IsCompact K := compact d y i r s
  let v := K.indicator w
  obtain ⟨C,j⟩ := c.exists_bound_of_continuousOn a.continuousOn
  have b (z : State) : ‖v z‖ ≤ max C 0 := by
    by_cases m : z ∈ K
    · rw [show v z = w z from indicator_of_mem m _]
      exact (j z m).trans (le_max_left _ _)
    simp [v,m]
  have t := p.conditioned _ h v (a.measurable.indicator c.measurableSet) _ b
  have i₀ : (fun z : State => v z * u.1 z) =ᵐ[incoming D y i r s] (fun z => w z * u.1 z) := by
    filter_upwards [incoming_inside d y i l] with z e
    rw [show v z = w z from indicator_of_mem e _]
  have j₀ : (fun z => v z.1 * u.1 z.2) =ᵐ[P] (fun z => w z.1 * u.1 z.2) := by
    filter_upwards [endpoints p d l] with z e
    rw [show v z.1 = w z.1 from indicator_of_mem e.1 _]
  have k₀ : (fun z => v z.1 * u.2.1 z.2) =ᵐ[Q] (fun z => w z.1 * u.2.1 z.2) := by
    filter_upwards [visits p d l] with z e
    rw [show v z.1 = w z.1 from indicator_of_mem e.1 _]
  rwa [integral_congr_ae i₀,integral_congr_ae j₀,integral_congr_ae k₀] at t

/-- Integration against the initial index preserves generator integrability. -/
theorem visit_int (d : Regular D) (l : r ≤ s)
    (h : Integrable u.2.1 (occupied D y i r s)) (a : Continuous w) :
    Integrable (fun z => w z.1 * u.2.1 z.2) Q := by
  rw [← p.occupation] at h
  obtain ⟨C,j⟩ := (compact d y i r s).exists_bound_of_continuousOn a.continuousOn
  exact (h.comp_measurable measurable_snd).bdd_mul
    (a.comp continuous_fst).aestronglyMeasurable
    ((visits p d l).mono fun z e => j _ e.1)

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
