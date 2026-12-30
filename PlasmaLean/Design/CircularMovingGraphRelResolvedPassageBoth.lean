/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageSize
public import PlasmaLean.Design.CircularMovingGraphRelResolvedGrossSimultaneous

/-! # Two-sided contact counts on the two actual surfaces -/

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

variable {B : Space → Space} {k : Collar B} {U V : Set Space} {r₀ : Patch k U}
    {t : ℝ} {ψ : ℕ → ℝ → ℝ} {κ : ℕ → ℝ} {N : ℝ}

variable {P : Measure Book} {K C E Y : ℝ} {r : Measurement d}

variable {α₀ L₀ H₀ l joules : ℝ} {Q : Fin 4 → Measure Book}
    {X : Gross.Angle → Space} {T : Set Space}

/-- One law per thermal species serves both tori and both directions.
The same constants apply on all four laws. -/
structure Sharp (r : Measurement d) (Q : Fin 4 → Measure Book) (L₀ H₀ : ℝ) : Prop where
  inner : Readings r (torusMap v.pair.R v.pair.z) (core v.pair.R v.pair.z) Q L₀ H₀
  outer : Readings r (torusMap v.pair.S v.pair.w) (core v.pair.S v.pair.w) Q L₀ H₀

theorem Paired.sharp (a : Paired b W w Λ L₀ H₀) (p : 0 < L₀) (q : 0 < H₀)
    (h : Measured r y K C) (obs : ObservationDomain v W w Λ A D)
    (g : ∀ i, Process D r.system i (Q i)) (s : ∀ i, 0 ≤ α i)
    {frac : ℝ} (c : r.Survey l frac joules) :
    Sharp r Q L₀ H₀ := by
  obtain ⟨px,xy,_⟩ := v.markers.growth (regular_core v.v.dom.inner v.v.dom.ci)
  have mo : IsOpen (core v.pair.S v.pair.w) :=
    v.pair.two.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have mi : IsOpen (core v.pair.R v.pair.z) :=
    v.pair.one.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  exact ⟨Counts.readings p q (a.inner h obs g s) h obs g mi.measurableSet px
      (fun _ j => h.preserved.clear.inner (subset_closure (v.pair.nest (subset_closure j)))) c.first,
    Counts.readings p q (a.outer h obs g s) h obs g mo.measurableSet (px.trans xy)
      (fun _ j => h.preserved.clear.inner (subset_closure j)) c.second⟩

end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
