/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceTorus
public import PlasmaLean.Design.CircularMovingGraphRelResolvedContactSurvey

/-! # The same contact laws count every repeated thermal passage -/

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

variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {R Z : ℝ → ℝ → ℝ}
    {δ ρ l frac joules : ℝ}

open Gross.Clock Gross.Cone
variable {D : Set Space}

namespace Orbit.Magnetic.Passage.Rice
open Gross.Tree Gross.Tree.Kinetic

variable {i : Fin 4} {P : Measure Book} {r : Measurement d}

/-- Both marked cells with all four thermal labels, including helium,
on one and the same family of laws. -/
def Marked (r : Measurement d) (Q : Fin 4 → Measure Book) : Prop :=
  ∀ i : Fin 4, ∀ σ : ℝ, |σ| = 1 →
    let ℓ := SI.light * Λ
    Exact (Q i) (Gross.region (core v.pair.R v.pair.z) ℓ) σ
        (r.transfer (ℓ • torusMap v.pair.R v.pair.z) i (fun _ => 1) σ I) ∧
      Exact (Q i) (Gross.region (core v.pair.S v.pair.w) ℓ) σ
        (r.transfer (ℓ • torusMap v.pair.S v.pair.w) i (fun _ => 1) σ I)

theorem survey (h : d.Preserved y r.cells)
    (o : ObservationDomain v W w Λ A D) {Q : Fin 4 → Measure Book}
    (a : r.ContactSurvey D l frac joules Q) : Marked r Q :=
  fun i _ s => (a.laws i).elim fun _ z => marked_exact h o z.toDynamics s

end Orbit.Magnetic.Passage.Rice
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
