/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticRapidLength
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRapidReady
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticTen

/-! # A simultaneous bound on two tori for all thermal scattering rates -/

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

namespace Rapid


theorem probes (h : Surface k v ε W U M₀) : Probes k :=
  fun i _ p => ready k h.smooth h.geom.compact i p

/-- The strip constants and lower threshold on length precede the choice of
rates and apply to every measured realization above that threshold. -/
theorem simultaneous (v : Device τ β) :
    ∃ δ > (0:ℝ), ∀ W ⊆ thickening δ (faces v),
      ∀ {c : ℝ} {x : Zone v.a c 1} {ε : ℝ} {u : Traces v} {J : Gaps u} {M : ℝ},
      ∀ b : Family J x (Spatial.chargeUnit ε) M 10, 0 < ε →
      ∃ Z > (0:ℝ), ∀ w, ∀ᶠ Λ in atTop, Devices b W Z w Λ := by
  obtain ⟨δ,q,k⟩ := surfaces v
  refine ⟨δ,q,?_⟩
  intro W s c x ε u J M b a
  obtain ⟨k,m,M₁,M₂,i,o⟩ := k W s ε a
  exact lengths b i o (probes i) (probes o)

variable {Z l joules : ℝ}

structure Survey (r : Measurement d) (Z l t joules : ℝ) : Prop where
  size : Devices b W Z w Λ
  paths : ∃ D, r.ExitControl D l t ∧ ∃ Q, r.ContactSurvey D l t joules Q ∧
    Both v (SI.light*Λ) t Q ∧ Rates v (SI.light*Λ) Z α Q

theorem survey (s : Devices b W Z w Λ) (h : Measured r y K C)
    (a : ∀ i, 0 ≤ α i) (f : Witnesses r l t joules) : Survey r Z l t joules := by
  obtain ⟨D,z,Q,q,u⟩ := f.paths
  obtain ⟨A,o⟩ := z.observed
  exact ⟨s,D,z,Q,q,u,s.rates h o a
    (fun i => (q.laws i).elim fun _ g => g.toProcess)⟩

end Rapid

end Magnetic

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
