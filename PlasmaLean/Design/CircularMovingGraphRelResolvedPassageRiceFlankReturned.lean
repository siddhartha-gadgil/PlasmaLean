/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceFlankRatio
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLongSuccessor

/-! # The directional denominator and numerator count actual recorded pairs -/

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

def dirReturned (A : Set Space) (σ r : ℝ) (z : Kinetic.Book) :=
  times A σ z ∩ returned A r z

variable {r : ℝ}

theorem Good.mem_dirReturned (h : Good A i z) (l : r ≤ 10) :
    t ∈ dirReturned A σ r z ↔ t ∈ times A σ z ∧
      ∃ s ∈ hits A z, t < s ∧ t+r < s ∧ ∀ u ∈ hits A z, t < u → s ≤ u := by
  rw [dirReturned,Finset.mem_inter,h.mem_returned l]
  exact and_congr_right fun m => and_iff_right (h.mem_times.mp m).1

theorem Good.dirReturned_count (h : Good A i z) (σ : ℝ) (p : r ≤ 10) :
    count (dirReturned A σ r) z = count (late A σ r) z - count (late A σ 10) z := by
  have k := p.trans_lt (by norm_num : (10:ℝ) < 11)
  have e : dirReturned A σ r z = late A σ r z \ late A σ 10 z := by
    ext t
    have m := h.mem_all (t:=t)
    rw [dirReturned,← h.delay_filter k,← h.delay_filter (by norm_num : (10:ℝ) < 11)]
    simp only [returned,Finset.mem_inter,Finset.mem_sdiff,Finset.mem_filter,m,h.mem_times]
    tauto
  have l : late A σ 10 z ⊆ late A σ r z := by
    rw [← h.delay_filter k,← h.delay_filter (by norm_num : (10:ℝ) < 11)]
    exact fun _ m => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp m).1,p.trans_lt (Finset.mem_filter.mp m).2⟩
  simp only [count,e,Finset.card_sdiff_of_subset l,Nat.cast_sub (Finset.card_le_card l)]

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
