/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableFinite

/-! # A full thermal-law interface-contact theorem without prescribed surfaces -/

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

open Gross.Tree.Kinetic

open Rel.Kernel.Local.Reaction Rel.Transfer
open MeteredRun Conduction Planar.Kinetic
namespace Orbit.Magnetic
open Occupation.Variable
variable {B : Space → Space} {k : Collar B} {R : Measure Book}
    {K C P V σ ρ η ζ ξ Θ H : ℝ} {i : Fin 4} {D U : Set Space} {r : Measurement d}

open Gross.Tree.Kinetic.Joint

variable {T : Set Space} {j : PulseSpecies}

variable {ℓ a₀ N Q H₀ G : ℝ}

namespace Interface
variable {O : Set Space}

/-- Actual finite measured pulses with an arbitrarily small cap on the
number of distinct histories reaching either launch pressure interface.
The total is compared to the time-zero population of each original
thermal species in the larger protected marked cell. -/
theorem realized (pt : 0 < τ) (pb : 0 < β) (pe : 0 < ε) (ha : ∀ i, 0 ≤ α i)
    (goal : 0 < frac) :
    ∃ v : Device τ β, ∃ x : Zone v.a 52000 1, ∃ y : Zone v.a 52000 0.9,
      ∃ W u, ∃ J : Gaps (v:=v) u, ∃ M S, Fitted J W M S ∧
        ∃ b : Family J x (Spatial.chargeUnit ε) M 10, Covers b y ∧
        ∃ L F, ∃ hi : Rel.Collision.A+7000 ≤ F, ∃ w Λ K C : ℝ,
          ∃ d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3),
            ∃ r : Measurement d, ∃ A D R, ObservationDomain v W w Λ A D ∧
            Observed r y D R frac K C := by
  obtain ⟨v,_⟩ := device_with_transport τ β pt pb
  obtain ⟨x,y,_⟩ := v.zones 52000 (by norm_num)
  obtain ⟨W,u,J,M,S,p,b,q,L,_,h⟩ := finite_devices v x y pe ha goal
  let F := max L (Rel.Collision.A+7000)
  have hi : Rel.Collision.A+7000 ≤ F := le_max_right _ _
  obtain ⟨K,C,a⟩ := h L le_rfl F (le_max_left _ _) hi
  obtain ⟨w,z⟩ := a.exists
  obtain ⟨Λ,t⟩ := z.exists
  exact ⟨v,x,y,W,u,J,M,S,p,b,q,L,F,hi,w,Λ,K,C,t⟩

end Interface
end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
