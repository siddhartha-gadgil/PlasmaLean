/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitSteady
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockRound

/-! # First exits from any protected cut under the scalar transport laws -/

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

namespace Measurement
variable (r : Measurement d)

variable (h : d.Preserved y r.cells)
variable (k : ObservationDomain v W w Λ A D)
include h k

/-- Every active time slice and every measurable birth cohort, for each
admissible spatial law. Stocks and signed sources come from this same
solution. The energy law transports energy parcels, in joules. -/
theorem first_exits {B : Set Space} (sub : B ⊆ protectedSI v W w Λ) (u : Gross.Thin B frac) :
    Gross.Clock.Protection D r.system r.input.state.signals B frac := by
  have e := sub.trans k.inner
  have p := r.recorded h k
  have c (i) := (r.steady_count h i).mono sub
  have v (i) := (r.steady_kinetic h i).mono sub
  have l (i) := (r.steady_source h i).mono sub
  have a (i) := (r.steady_born h i).mono sub
  have j (i) := (r.steady_work h i).mono sub
  constructor
  · exact fun i => (p.species i).protected (c i) (l i) e u
  · exact fun i => (p.thermal i).protected (v i) ((a i).add (j i)) e u
  · intro i
    have q := l (position i)
    rw [r.moments.particles] at q
    exact (p.particles i).protected (c (position i)) q e u
  have q := Gross.Clock.Uniform.sum a
  rw [r.moments.energy] at q
  exact p.energy.protected (Gross.Clock.Uniform.sum v) (q.add (Gross.Clock.Uniform.sum j)) e u

theorem marked_exits (p : v.ExitSize frac Λ) :
    let C := SI.light*Λ
    Gross.Clock.Protection D r.system r.input.state.signals (Gross.region (core v.pair.R v.pair.z) C) frac ∧
    Gross.Clock.Protection D r.system r.input.state.signals (Gross.region (core v.pair.S v.pair.w) C) frac :=
  ⟨r.first_exits h k (physical_region d.length (fun _ i =>
    h.clear.inner (subset_closure (v.pair.nest (subset_closure i))))) p.1,
    r.first_exits h k (physical_region d.length (fun _ i => h.clear.inner (subset_closure i))) p.2⟩

theorem ball_exits (p : v.Fits U δ) (m : ρ ∈ Ioc (0:ℝ) ((SI.light*Λ)*δ)) :
    Gross.Clock.Protection D r.system r.input.state.signals
      (ball ((SI.light*Λ) • U) ρ) (3*(SI.light*10)/ρ) :=
  r.first_exits h k (subset_closure.trans (r.physical_ball h p m)) (Gross.ball_thin _ m.1)

end Measurement

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
