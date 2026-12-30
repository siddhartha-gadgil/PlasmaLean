/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceShortAlternate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLateTotal

/-! # The next hit and separated passages -/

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

namespace Encounter
variable {z : Book} {σ Δ t u : ℝ}

/-- A passage without a return by Δ, counting termination or the end
of observation as a censoring event in this exceptional class. -/
def late (A : Set Space) (σ Δ : ℝ) (z : Book) : Finset ℝ :=
  times A σ z \ quick A σ Δ z

theorem Good.before (h : Good A i z) (l : t ∈ times A σ z)
    (b : u ∈ hits A z) (g : t < u) (q : u ≤ t + Δ) : t ∈ quick A σ Δ z := by
  apply mem_quick.mpr
  let T := h.finite.toFinset.filter (t < ·)
  have a (s) : s ∈ T ↔ s ∈ hits A z ∧ t < s := by simp [T]
  have p : u ∈ T := (a _).mpr ⟨b,g⟩
  have ne : T.Nonempty := ⟨_,p⟩
  have j := (a _).mp (T.min'_mem ne)
  have i (s) (k : s ∈ hits A z) (w : t < s) := T.min'_le s ((a _).mpr ⟨k,w⟩)
  refine ⟨l,_,h.mem_times.mpr ⟨j.1,?_⟩,j.2,(T.min'_le u p).trans q⟩
  rw [← (h.mem_times.mp l).2]
  exact h.alternate (h.mem_times.mp l).1 j.1 j.2 fun s x y => x.2.not_ge (i _ y x.1)


theorem Good.spaced (h : Good A i z) (f : t ∈ late A σ Δ z)
    (b : u ∈ hits A z) (g : t < u) : t+Δ < u := by
  obtain ⟨w,k⟩ := Finset.mem_sdiff.mp f
  exact lt_of_not_ge fun s => k (h.before w b g s)

end Encounter

end Orbit.Magnetic.Passage.Rice
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
