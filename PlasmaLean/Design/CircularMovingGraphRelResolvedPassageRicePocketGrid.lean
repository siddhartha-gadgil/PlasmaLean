/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRicePocketPacking

/-! # A positively long grid of disjoint interior bins -/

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

variable {U : Set Space}

variable {s δ : ℝ}

namespace Capped

theorem grid_exists (p : 0 < δ) (q : 0 < Δ) :
    ∃ J : Finset ℕ, δ/3 ≤ J.card * Δ ∧
      ∀ j ∈ J, centre Δ j ∈ Icc (1:ℝ) (1+δ) := by
  have a : 0 < 3*Δ := by positivity
  refine ⟨Finset.range (⌊δ/(3*Δ)⌋₊+1),?_,?_⟩
  · rw [Finset.card_range,Nat.cast_add,Nat.cast_one]
    have r := (div_lt_iff₀ a).mp (Nat.lt_floor_add_one (δ/(3*Δ)))
    linarith only [r]
  intro j m
  have w : (j : ℝ) ≤ (⌊δ/(3*Δ)⌋₊:ℝ) :=
    Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp m))
  have y := (le_div_iff₀ a).mp (w.trans (Nat.floor_le (by positivity)))
  exact ⟨le_add_of_nonneg_right (by positivity),add_le_add_right y _⟩

end Capped

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
