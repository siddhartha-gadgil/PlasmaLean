/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerIndicator

/-! # Counting arbitrary Borel events of encounter phase -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

namespace Encounter
variable {k : Preparation} {P : Measure Kinetic.Book} {g u₀ : Kinetic.State → ℝ}
  {j : Chart A X} {ξ : Zone k c 1}

/-- Count or weight each physical crossing exactly once. -/
def collect (A : Set Space) (σ : ℝ) (G : Kinetic.State → ℝ≥0∞) (z : Kinetic.Book) :=
  ∑ t ∈ times A σ z, G (travel z t)

def intensity (j : Chart A X) (ξ : Zone k c 1) (i : Fin 4) (σ : ℝ)
    (G : Kinetic.State → ℝ≥0∞) (z : Incident) :=
  ENNReal.ofReal (price j ξ i σ z) * G (Chart.mark X z)

structure Tallies (j : Chart A X) (ξ : Zone k c 1) (i : Fin 4) (σ : ℝ)
    (P : Measure Kinetic.Book) (G : Kinetic.State → ℝ≥0∞) : Prop where
  paths : AEMeasurable (collect A σ G) P
  area : Measurable (intensity j ξ i σ G)
  eq : (∫⁻ z, collect A σ G z ∂P) = ∫⁻ z, intensity j ξ i σ G z ∂base ξ i

theorem intensity_meas {G : Kinetic.State → ℝ≥0∞} (h : Measurable G) :
    Measurable (intensity j ξ i σ G) :=
  (price_cont j ξ i σ).measurable.ennreal_ofReal.mul (h.comp j.mark_cont.measurable)

theorem Reads.nonnegative (a : Reads j ξ i σ P g) (c : Measurable g) (l : ∀ s, 0 ≤ g s) :
    Tallies j ξ i σ P (fun s => ENNReal.ofReal (g s)) := by
  have v : collect A σ (fun s => ENNReal.ofReal (g s)) =
      fun z => ENNReal.ofReal (sum A σ g z) := by
    funext z
    exact (ENNReal.ofReal_sum_of_nonneg (fun _ _ => l _)).symm
  constructor
  · rw [v]
    exact a.left.aemeasurable.ennreal_ofReal
  · exact intensity_meas c.ennreal_ofReal
  have m : 0 ≤ᵐ[P] sum A σ g :=
    ae_of_all _ fun _ => Finset.sum_nonneg (fun _ _ => l _)
  have n : 0 ≤ᵐ[base ξ i] weighted j ξ i σ g :=
    (price_nonneg j ξ i σ).mono fun _ k => mul_nonneg k (l _)
  rw [v,← ofReal_integral_eq_lintegral_ofReal a.left m,a.eq,
    ofReal_integral_eq_lintegral_ofReal a.right n]
  apply lintegral_congr_ae
  filter_upwards [price_nonneg j ξ i σ] with z h
  exact ENNReal.ofReal_mul h

theorem Tallies.event (a : ∀ g, Continuous g → Reads j ξ i σ P g)
    {E : Set Kinetic.State} (e : MeasurableSet E) :
    Tallies j ξ i σ P (E.indicator (fun _ => 1)) := by
  have q : E.indicator (fun _ => (1:ℝ≥0∞)) =
      fun s => ENNReal.ofReal (E.indicator (fun _ => (1:ℝ)) s) := by
    funext s
    by_cases k : s ∈ E <;> simp [k]
  rw [q]
  exact (Reads.event a e).nonnegative (measurable_const.indicator e)
    (fun s => by by_cases k : s ∈ E <;> simp [k])

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
