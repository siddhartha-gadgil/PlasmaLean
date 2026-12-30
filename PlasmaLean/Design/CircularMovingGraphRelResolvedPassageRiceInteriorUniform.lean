/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceInteriorStock

/-! # Common open momentum bands on unions of time sets -/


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
open Gross.Tree Gross.Transition
namespace IntervalTest
variable {Δ δ s : ℝ}
namespace Interior
variable {a₀ : Preparation}

structure Band (x : Zone a₀ c 1) (i : Fin 4) (n : Space) (T : Set ℝ) where
  cell : Set Space
  ε : ℝ
  count : ℝ
  speed : ℝ
  regular : IsOpen cell
  tolerance : 0 < ε
  positive : 0 < count
  moving : 0 < speed
  mass : ∀ t ∈ T, ENNReal.ofReal count ≤ Gross.phase x i t cell
  transverse : ∀ p ∈ cell, ∀ m : Space, dist m n < ε →
    ∀ t : ℝ, 1 ≤ t → speed ≤ t * Rapid.weight i t p * ⟪p,m⟫ * ⟪SI.speed i p,m⟫

namespace Band

variable {ξ : Zone a₀ c 1} {T T' : Set ℝ}

def empty (x : Zone a₀ c 1) (i : Fin 4) (n : Space) : Band x i n ∅ :=
  ⟨∅,1,1,1,isOpen_empty,one_pos,one_pos,one_pos,by simp,by simp⟩

def shrink (a : Band ξ i n T) (q : T' ⊆ T) : Band ξ i n T' :=
  { a with mass := fun t h => a.mass t (q h) }

def merge (a : Band ξ i n T) (b : Band ξ i n T') : Band ξ i n (T ∪ T') := by
  refine ⟨a.cell ∪ b.cell,min a.ε b.ε,min a.count b.count,min a.speed b.speed,
    a.regular.union b.regular,lt_min a.tolerance b.tolerance,lt_min a.positive b.positive,
    lt_min a.moving b.moving,?_,?_⟩
  · intro t u
    rcases u with h|h
    · exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans
        ((a.mass _ h).trans (measure_mono subset_union_left))
    exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans
      ((b.mass _ h).trans (measure_mono subset_union_right))
  intro p h m l t q
  rcases h with h|h
  · exact (min_le_left _ _).trans (a.transverse p h m (lt_min_iff.mp l).1 t q)
  exact (min_le_right _ _).trans (b.transverse p h m (lt_min_iff.mp l).2 t q)

end Band

end Interior
end IntervalTest
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
