/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticBoth
public import PlasmaLean.Design.CircularMovingGraphRelResolvedContactSurvey

/-! # One kinetic law for magnetic, thermal and boundary measurements -/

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


open Gross.Tree.Kinetic

namespace Orbit

variable {A D U : Set Space} {B : Space → Space} {k : Collar B}
    {K C P : ℝ} {i : Fin 4} {R : Measure Book} {r : Measurement d}

variable {V Δ : ℝ} {H : Set Space}
open Gross.Tree.Kinetic.Joint

namespace Magnetic

variable {m : Mask k} {ℓ ρ : ℝ}

variable {L₀ M₀ t : ℝ} {j : PulseSpecies}


/-- The same paths carry all crossing and energy measurements, and also
the two-sided magnetic bounds with their geometric scale criteria. -/
structure Witnesses (r : Measurement d) (l t joules : ℝ) : Prop where
  sizes : Sized b W α w Λ t
  paths : ∃ D, r.ExitControl D l t ∧ ∃ Q,
    r.ContactSurvey D l t joules Q ∧ Both v (SI.light*Λ) t Q

theorem witnesses (h : Measured r y K C) (f : Sized b W α w Λ t)
    (p : ∀ i, 0 ≤ α i) (obs : ObservationDomain v W w Λ A D)
    {l joules : ℝ} (pl : 0 < l) (pt : 0 < t) (marks : v.ExitSize t Λ)
    (big : 30/(t*l) ≤ Λ) (sur : r.Survey l t joules) : Witnesses r l t joules := by
  have c := r.exit_control h.preserved obs pl pt marks big
  obtain ⟨Q,s⟩ := r.thermal_survey h c sur pl p
  refine ⟨f,D,c,Q,r.contact_survey h.preserved h.fields s pl,f.both h obs p ?_⟩
  exact fun i => (s.laws i).elim fun _ g => g.toProcess

end Magnetic

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
