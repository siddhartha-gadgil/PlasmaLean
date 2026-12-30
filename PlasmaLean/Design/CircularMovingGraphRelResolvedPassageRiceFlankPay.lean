/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceFlankGrowth

/-! # Recover directional mean duration from the long recorded returns -/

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

theorem Good.dir_pay (g : Good A i z) (σ : ℝ) (q : r < 10) :
    count (late A σ r) z*r + count (late A σ 10) z*(10-r) ≤ dirCost A σ 10 z := by
  have h := Finset.sum_le_sum (s:=times A σ z)
    (fun t _ => Capped.pay (allTimes A z) q t)
  rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,
    g.delay_filter (q.trans (by norm_num : (10:ℝ) < 11)),
    g.delay_filter (by norm_num : (10:ℝ) < 11)] at h
  simpa only [Finset.sum_const,nsmul_eq_mul,count,dirCost] using h

theorem ClockData.dir_pay (h : ClockData P A i) (s : |σ| = 1) (q : r < 10) :
    r * (dirLag P A σ r - dirLag P A σ 10) ≤ dirTotal P A σ 10 - 10 * dirLag P A σ 10 := by
  have a := (h.late s r).mul_const r
  have b := (h.late s 10).mul_const (10-r)
  have t := h.good.mono fun _ g => g.dir_pay σ q
  have j := integral_mono_ae (a.add b) (h.dirCost s (by norm_num : (0:ℝ) < 10)) t
  simp only [Pi.add_apply] at j
  rw [integral_add a b,integral_mul_const,integral_mul_const] at j
  unfold dirLag dirTotal
  linarith only [j]

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
