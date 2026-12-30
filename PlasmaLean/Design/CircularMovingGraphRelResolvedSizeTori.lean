/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedSizeRadius

/-! # Necessary radii for both marked tori in the same ten-second experiment -/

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

open CrossingSize
namespace Measurement
variable (r : Measurement d)

variable (h : d.Preserved y r.cells)
include h

theorem torus_floor (e : EmbeddedTorus R Z)
    (k : Bornology.IsBounded (core R Z))
    (j : expand Λ (core R Z) ⊆ shieldInner v W w Λ)
    (t : r.Crossings (torusMap R Z) (core R Z) frac joules)
    (u : range ((SI.light*Λ) • torusMap R Z) ⊆ closedBall U ρ) :
    1070259075.06 ≤ frac * ρ := by
  have o : IsOpen (core R Z) :=
    e.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  refine r.scaled_floor h e.toPeriodicC2Torus.contDiff_torusMap o.measurableSet j k ?_ t u
  obtain ⟨_,_,a⟩ := Flights.torus_square e.toPeriodicC2Torus
  rw [angularCell,← a]
  exact component_frontier e.periodicTorus.isCompact_range_torusMap.isClosed _

theorem marked_floor (s : r.Survey l frac joules)
    (u : range ((SI.light*Λ) • torusMap v.pair.R v.pair.z) ⊆ closedBall U ρ ∨
      range ((SI.light*Λ) • torusMap v.pair.S v.pair.w) ⊆ closedBall U ρ) :
    1070259075.06 ≤ frac * ρ := by
  have k : Bornology.IsBounded (core v.pair.S v.pair.w) :=
    v.v.dom.ci.isBounded.subset (subset_closure.trans (v.markers.inside.trans subset_closure))
  rcases u with a|a
  · exact r.torus_floor h v.pair.one.emb (k.subset v.pair.strict.subset)
      (fun _ i => h.clear.inner (subset_closure (v.pair.nest (subset_closure i)))) s.first a
  exact r.torus_floor h v.pair.two.emb k (fun _ i => h.clear.inner (subset_closure i)) s.second a

/-- The one-percent gross budget alone forces this physical size already
on each marked surface, before enclosing the rest of the machine. -/
theorem marked_one_percent (s : r.Survey l 0.01 joules)
    (u : range ((SI.light*Λ) • torusMap v.pair.R v.pair.z) ⊆ closedBall U ρ ∨
      range ((SI.light*Λ) • torusMap v.pair.S v.pair.w) ⊆ closedBall U ρ) :
    107025907506 ≤ ρ := by
  linarith only [r.marked_floor h s u]


theorem device_floor (s : r.Survey l frac joules)
    (u : Gross.region (core v.v.R v.v.z) (SI.light*Λ) ⊆ closedBall U ρ) :
    1070259075.06 ≤ frac * ρ := by
  refine r.marked_floor h s (U:=U) (Or.inl ?_)
  rintro _ ⟨q,rfl⟩
  apply u
  have f := h.clear.first
  rw [torusMap_dilate] at f
  exact ⟨torusMap v.pair.R v.pair.z q,(expand_mem d.length).mp (f (mem_range_self q)).1,rfl⟩

end Measurement

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
