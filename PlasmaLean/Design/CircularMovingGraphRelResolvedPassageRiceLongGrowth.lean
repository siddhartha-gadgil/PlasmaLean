/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceCapHits

/-! # Capped growth is controlled by late passages -/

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

namespace Capped
variable {B : Finset ℝ} {r u : ℝ}

theorem extend (p : 0 < r) (t : ℝ) :
    delay B u t ≤ delay B r t + if r < delay B u t then u else 0 := by
  split
  · exact delay_le.trans (le_add_of_nonneg_left (delay_pos p).le)
  rw [add_zero]
  rcases mem_options.mp (delay_mem (F:=B) (d:=r) (t:=t)) with e|⟨s,h,g,e⟩
  · rw [e]
    exact le_of_not_gt ‹¬ r < delay B u t›
  rw [← e]
  exact delay_le_gap h g

theorem growth (p : 0 < r) :
    total B u ≤ total B r + u * ((B.filter (fun t => r < delay B u t)).card : ℝ) := by
  apply (Finset.sum_le_sum (s:=B) (fun t _ => extend (B:=B) (u:=u) p t)).trans
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,
    mul_comm (↑_ : ℝ) u]
  exact le_rfl

theorem ceiling : total B r ≤ r * B.card := by
  refine (Finset.sum_le_sum (s:=B) (fun t _ => delay_le (F:=B) (d:=r) (t:=t))).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,mul_comm]

end Capped


def lag (P : Measure Kinetic.Book) (A : Set Space) (r : ℝ) :=
  ∫ z, tailCount A r z ∂P

def spanCost (P : Measure Kinetic.Book) (A : Set Space) (r : ℝ) :=
  ∫ z, Encounter.cost A r z ∂P

variable {r u : ℝ}

theorem ClockData.growth (h : ClockData P A i) (p : 0 < r) (q : r < u) :
    spanCost P A u ≤ spanCost P A r + u * lag P A r := by
  rw [lag,← integral_const_mul,spanCost,spanCost,
    ← integral_add (h.cost p) ((h.tail r).const_mul u)]
  apply integral_mono_ae (h.cost (p.trans q)) ((h.cost p).add ((h.tail r).const_mul u))
  filter_upwards [h.good] with z g
  simp only [Pi.add_apply,g.tail_count q]
  exact Capped.growth p

theorem ClockData.all_sum (h : ClockData P A i) :
    count (allTimes A) =ᵐ[P] count (times A 1) + count (times A (-1)) := by
  filter_upwards [h.good] with z g
  simp only [count,allTimes,Finset.card_union_of_disjoint g.disjoint_times,
    Nat.cast_add,Pi.add_apply]

theorem ClockData.all_fin (h : ClockData P A i) :
    Integrable (count (allTimes A)) P :=
  ((h.finite 1 abs_one).add (h.finite (-1) (by simp))).congr h.all_sum.symm

def traffic (P : Measure Kinetic.Book) (A : Set Space) :=
  ∫ z, count (allTimes A) z ∂P

theorem ClockData.cap_ceiling (h : ClockData P A i) (p : 0 < r) :
    spanCost P A r ≤ r * traffic P A := by
  rw [traffic,← integral_const_mul]
  exact integral_mono (h.cost p) (h.all_fin.const_mul r) (fun _ => Capped.ceiling)

theorem ClockData.lag_ceiling (h : ClockData P A i) (r : ℝ) :
    lag P A r ≤ traffic P A := by
  apply integral_mono_ae (h.tail r) h.all_fin
  filter_upwards [h.good] with z g
  rw [g.tail_count (lt_add_one r)]
  exact Nat.cast_le.mpr (Finset.card_filter_le ..)

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
