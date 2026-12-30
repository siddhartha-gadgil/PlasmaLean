/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLateMajorant
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerCrossings

/-! # An area budget for delayed or missing returns -/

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
variable {Y : SI.System W} {P : Measure Kinetic.Book} {z : Kinetic.Book}
    {t Δ : ℝ}

/-- Count passages with no return by the chosen deadline. This includes
the final crossing even when the record ends before the deadline. -/
def Delayed (Q : Fin 4 → Measure Kinetic.Book) (U : Set Space)
    (α : Fin 6 → ℝ) (ℓ a η : ℝ) : Prop :=
  ∀ i : Fin 4, ∀ σ : ℝ, |σ| = 1 → a ≤ α i.castSucc.castSucc →
    ∃ H : Kinetic.Book → ℝ, Integrable H (Q i) ∧
      (∀ᵐ z ∂Q i, ((late (Gross.region U ℓ) σ (a / α i.castSucc.castSucc) z).card : ℝ) ≤ H z) ∧
      (∫ z, H z ∂Q i) ≤ η * ℓ^2

def LateAt (b : Family J x (Spatial.chargeUnit ε) M 10) (W U : Set Space)
    (w Λ a η : ℝ) : Prop :=
  ∀ {L F K C : ℝ} {A D : Set Space} {S : ℝ → Ray.MatrixField}
    {y : Zone v.a c 0.9} {hi : Rel.Collision.A+7000 ≤ F} {α : Fin 6 → ℝ}
    {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}
    {r : Measurement d} {Q : Fin 4 → Measure Kinetic.Book},
    Measured r y K C → ObservationDomain v W w Λ A D →
    (∀ i, Kinetic.Dynamics D r.system i (Q i)) →
    (∀ i, ∀ᵐ z ∂Q i, Good (Gross.region U (SI.light*Λ)) i z) →
    Delayed Q U α (SI.light*Λ) a η

structure BothLate (b : Family J x (Spatial.chargeUnit ε) M 10) (W : Set Space)
    (w Λ a η : ℝ) : Prop where
  inner : LateAt b W (PhaseData.core v.pair.R v.pair.z) w Λ a η
  outer : LateAt b W (PhaseData.core v.pair.S v.pair.w) w Λ a η

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
