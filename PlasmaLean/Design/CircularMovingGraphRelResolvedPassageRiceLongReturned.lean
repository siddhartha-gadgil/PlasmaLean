/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLongGeometric

/-! # Excluding the final passage from a measured tail -/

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

variable {u r : ℝ}

theorem ClockData.lag_anti (h : ClockData P A i) (p : r ≤ u) :
    lag P A u ≤ lag P A r := by
  apply integral_mono_ae (h.tail _) (h.tail _)
  filter_upwards [h.good] with z g
  rw [g.tail_count (lt_add_one u),g.tail_count (p.trans_lt (lt_add_one u))]
  apply Nat.cast_le.mpr
  exact Finset.card_le_card (fun _ k =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp k).1,p.trans_lt (Finset.mem_filter.mp k).2⟩)

/-- All passages with an actual successor more than r seconds later,
pooling the two orientations. A terminal passage is never included. -/
def returned (A : Set Space) (r : ℝ) (z : Kinetic.Book) :=
  let F := allTimes A z
  F.filter (fun t => r < Capped.delay F 11 t) \
    F.filter (fun t => 10 < Capped.delay F 11 t)

theorem Good.returned_count (h : Good A i z) (p : r ≤ 10) :
    count (returned A r) z = tailCount A r z - tailCount A 10 z := by
  rw [h.tail_count (p.trans_lt (by norm_num : (10:ℝ) < 11)),h.tail_count (by norm_num : (10:ℝ) < 11)]
  have l : ∀ F : Finset ℝ, F.filter (fun t => 10 < Capped.delay F 11 t) ⊆
      F.filter (fun t => r < Capped.delay F 11 t) := fun _ _ k =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp k).1,p.trans_lt (Finset.mem_filter.mp k).2⟩
  simp only [count,returned,Finset.card_sdiff_of_subset (l _),
    Nat.cast_sub (Finset.card_le_card (l _))]


theorem ClockData.returned (h : ClockData P A i) (p : r ≤ 10) :
    Integrable (count (Encounter.returned A r)) P ∧
    (∫ z, count (Encounter.returned A r) z ∂P) = lag P A r - lag P A 10 := by
  have e : count (Encounter.returned A r) =ᵐ[P] tailCount A r - tailCount A 10 :=
    h.good.mono fun _ g => g.returned_count p
  exact ⟨((h.tail _).sub (h.tail _)).congr e.symm,
    (integral_congr_ae e).trans (integral_sub (h.tail _) (h.tail _))⟩

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
