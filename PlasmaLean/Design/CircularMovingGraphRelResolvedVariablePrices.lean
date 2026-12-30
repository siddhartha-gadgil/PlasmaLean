/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableLength

/-! # Separate drift, scattering, entry and field costs -/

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

def driftPrice (k : Collar B) (i : Fin 4) (L V a₀ M H : ℝ) :=
  H * (baseline k 1 i L V a₀ * powerCap M L 0)

def scatterPrice (k : Collar B) (i : Fin 4) (L a₀ α M H : ℝ) :=
  H * (angular k 1 i a₀ * (α * powerCap M L 2) +
    variance k 1 i a₀ * (α * powerCap M L 1))

def dynamicPrice (b : Family J x (Spatial.chargeUnit ε) M 10) (k : Collar B)
    (i : Fin 4) (L V a₀ α N Q η ζ ξ H : ℝ) :=
  H * entryCap (b.P.A+10*b.N) L N Q +
    scatterPrice k i L a₀ α (b.P.A+10*b.N) H +
    errorTerm k V a₀ η ζ ξ (10^20 * phaseCap b.P b.N L) (powerCap (b.P.A+10*b.N) L 0) H

theorem error_scale (k : Collar B) (l : 0 < ℓ) (p : 0 < a₀)
    (V η ζ ξ G H t : ℝ) :
    errorTerm k V (a₀/ℓ) η ζ ξ G H (ℓ^2*t) =
      ℓ^2 * errorTerm k V a₀ η ζ ξ G H t := by
  unfold errorTerm
  rw [show G * (ℓ^2*t*H) = ℓ^2*(G*(t*H)) by ring, Real.sqrt_mul (sq_nonneg ℓ),
    Real.sqrt_sq l.le]
  field_simp

theorem changing_scale (b : Family J x (Spatial.chargeUnit ε) M 10)
    (k : Collar B) (i : Fin 4) (l : 0 < ℓ) (p : 0 < a₀)
    (L V α N Q η ζ ξ H : ℝ) :
    changing b k ℓ i L V (a₀/ℓ) α N Q η ζ ξ (ℓ^2*H) =
      ℓ * driftPrice k i L V a₀ (b.P.A+10*b.N) H +
      ℓ^2 * dynamicPrice b k i L V a₀ α N Q η ζ ξ H := by
  unfold changing motionDensity driftPrice dynamicPrice scatterPrice
  rw [baseline_scale k i l p,angular_scale k i l p,variance_scale k i l p,
    error_scale k l p]
  field_simp
  ring

end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
