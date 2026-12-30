/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceCapSpan

/-! # Combining both orientations on a single path -/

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

def allTimes (A : Set Space) (z : Kinetic.Book) :=
  times A 1 z ∪ times A (-1) z

theorem Good.mem_all (h : Good A i z) :
    t ∈ allTimes A z ↔ t ∈ hits A z := by
  simp only [allTimes,Finset.mem_union,h.mem_times,← and_or_left]
  have : orientation A z t = 1 ∨ orientation A z t = -1 := by
    unfold orientation
    split <;> simp
  simp only [this,and_true]

theorem Good.disjoint_times (h : Good A i z) :
    Disjoint (times A 1 z) (times A (-1) z) := by
  apply Finset.disjoint_left.mpr
  intro t w q
  exact (by norm_num : (1:ℝ) ≠ -1) ((h.mem_times.mp w).2.symm.trans (h.mem_times.mp q).2)

variable {d : ℝ}

theorem Good.delay_filter (h : Good A i z) (p : Δ < d) (σ : ℝ) :
    (times A σ z).filter (fun t => Δ < Capped.delay (allTimes A z) d t) =
      late A σ Δ z := by
  ext t
  simp only [late,Finset.mem_sdiff,Finset.mem_filter,Capped.lt_delay_iff,p,true_and]
  refine and_congr_right fun m => ⟨?_,?_⟩
  · intro k b
    obtain ⟨_,u,j,q,l⟩ := mem_quick.mp b
    exact l.not_gt (k u (h.mem_all.mpr (h.mem_times.mp j).1) q)
  exact fun j _ q u => h.spaced (Finset.mem_sdiff.mpr ⟨m,j⟩) (h.mem_all.mp q) u

def tailCount (A : Set Space) (Δ : ℝ) (z : Kinetic.Book) :=
  count (late A 1 Δ) z + count (late A (-1) Δ) z

theorem Good.tail_count (h : Good A i z) (p : Δ < d) :
    tailCount A Δ z =
      (((allTimes A z).filter (fun t => Δ < Capped.delay (allTimes A z) d t)).card : ℝ) := by
  simp only [tailCount,count]
  rw [← h.delay_filter p 1,← h.delay_filter p (-1)]
  conv_rhs => arg 1; arg 1; arg 2; unfold allTimes
  rw [Finset.filter_union,Finset.card_union_of_disjoint
    (h.disjoint_times.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),Nat.cast_add]

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
