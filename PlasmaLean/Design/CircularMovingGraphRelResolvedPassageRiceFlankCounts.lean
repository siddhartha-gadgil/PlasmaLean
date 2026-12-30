/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceFlankIntegral
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLongLaw

/-! # Compare directional counts and costs with the two-way traffic -/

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

def dirLag (P : Measure Kinetic.Book) (A : Set Space) (σ r : ℝ) :=
  ∫ z, count (late A σ r) z ∂P

def dirTraffic (P : Measure Kinetic.Book) (A : Set Space) (σ : ℝ) :=
  ∫ z, count (times A σ) z ∂P

variable {r u : ℝ}

theorem ClockData.dir_anti (h : ClockData P A i) (s : |σ| = 1) (p : r ≤ u) :
    dirLag P A σ u ≤ dirLag P A σ r := by
  apply integral_mono_ae (h.late s _) (h.late s _)
  filter_upwards [h.good] with z g
  rw [count,count,← g.delay_filter (lt_add_one u),← g.delay_filter (p.trans_lt (lt_add_one u))]
  apply Nat.cast_le.mpr
  exact Finset.card_le_card (fun _ k =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp k).1,p.trans_lt (Finset.mem_filter.mp k).2⟩)

theorem ClockData.dir_le (h : ClockData P A i) (s : |σ| = 1) (r : ℝ) :
    dirLag P A σ r ≤ lag P A r := by
  apply integral_mono (h.late s _) (h.tail _)
  intro z
  rcases (abs_eq (by norm_num : 0 ≤ (1:ℝ))).mp s with e|e
  · rw [e,tailCount]
    exact le_add_of_nonneg_right (by unfold count; positivity)
  rw [e,tailCount]
  exact le_add_of_nonneg_left (by unfold count; positivity)

theorem ClockData.dir_le_traffic (h : ClockData P A i) (s : |σ| = 1) (r : ℝ) :
    dirLag P A σ r ≤ dirTraffic P A σ := by
  apply integral_mono (h.late s _) (h.finite _ s)
  intro z
  exact Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)

theorem ClockData.dir_traffic_le (h : ClockData P A i) (s : |σ| = 1) :
    dirTraffic P A σ ≤ traffic P A := by
  apply integral_mono_ae (h.finite _ s) h.all_fin
  filter_upwards [h.good] with z g
  exact Nat.cast_le.mpr (Finset.card_le_card fun _ e => g.mem_all.mpr (g.mem_times.mp e).1)

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
