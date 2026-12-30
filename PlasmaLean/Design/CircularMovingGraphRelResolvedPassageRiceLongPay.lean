/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLongTerminal

/-! # Summing actual next-encounter gaps without terminal contributions -/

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

variable {r : ℝ}

namespace Capped

theorem pay (F : Finset ℝ) (q : r < 10) (t : ℝ) :
    (if r < delay F 11 t then r else 0) + (if 10 < delay F 11 t then 10-r else 0) ≤
      delay F 10 t := by
  by_cases a : 10 < delay F 11 t
  · have e : delay F 10 t = 10 := by
      rcases mem_options.mp (delay_mem (F:=F) (d:=10) (t:=t)) with h|⟨u,h,l,j⟩
      · exact h
      have b := (lt_delay_iff.mp a).2 u h l
      have y := delay_le (F:=F) (d:=10) (t:=t)
      linarith
    simp [a,q.trans a,e]
  simp only [a,↓reduceIte,add_zero]
  split
  · exact (lt_delay_iff.mpr ⟨q,(lt_delay_iff.mp ‹r < delay F 11 t›).2⟩).le
  exact (delay_pos (by norm_num)).le

theorem pay_total (F : Finset ℝ) (q : r < 10) :
    ((F.filter (fun t => r < delay F 11 t)).card : ℝ) * r +
    ((F.filter (fun t => 10 < delay F 11 t)).card : ℝ) * (10-r) ≤ total F 10 := by
  have g := Finset.sum_le_sum (s:=F) (fun t _ => pay F q t)
  rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter] at g
  simpa only [Finset.sum_const,nsmul_eq_mul,total] using g

end Capped

theorem ClockData.pay (h : ClockData P A i) (q : r < 10) :
    r * (∫ z, count (Encounter.returned A r) z ∂P) ≤ spanCost P A 10 - 10 * lag P A 10 := by
  have t : ∀ᵐ z ∂P, tailCount A r z*r + tailCount A 10 z*(10-r) ≤ Encounter.cost A 10 z := by
    filter_upwards [h.good] with z g
    rw [g.tail_count (q.trans (by norm_num : (10:ℝ) < 11)),g.tail_count
      (by norm_num : (10:ℝ) < 11)]
    exact Capped.pay_total _ q
  have a := (h.tail r).mul_const r
  have b := (h.tail 10).mul_const (10-r)
  have j := integral_mono_ae (a.add b) (h.cost (by norm_num : (0:ℝ) < 10)) t
  simp only [Pi.add_apply] at j
  rw [integral_add a b,integral_mul_const,integral_mul_const] at j
  rw [(h.returned q.le).2,lag,lag,spanCost]
  linarith only [j]

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
