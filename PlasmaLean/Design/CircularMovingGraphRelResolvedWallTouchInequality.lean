/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallTouchSide

/-! # First visits forced by occupation of a local strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Interval
namespace WallDiffusion
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open Orbit.Magnetic
open Rel.Collision (H H_pos H_sq H_lipschitz timelike)

variable {W D : Set Space} {y : SI.System W} {i : Fin 4}
    {m r α M P : ℝ} {p q x : Space} {χ : Space → ℝ}

open WallBirth Bath.Burn.Retain
variable {d l : ℝ} {S : Set Space}


variable {Q E : Measure Book} {K β N : ℝ} {A U : Set Space}

variable {G : Set Book}

namespace Touch
variable {δ σ η C R : ℝ} {φ ζ : Space → ℝ} {z : Kinetic.State} {V : Set Space}

variable {u : Jet Kinetic.State} {T : Set Kinetic.State} {B n : ℝ}

variable {H : Set Book} {a b c : ℝ} {g : Kinetic.State → ℝ}
    {Z : Book}

/-- The entry side chooses a one-sided test, convex on that side.
A visit or an excursion is the only way to reverse its sign on the patch. -/
theorem force {w : Jet Kinetic.State}
    (j : Budget D y i ζ φ u δ r B n T) (k : Budget D y i ζ (-φ) w δ r B n T)
    (a : Near φ ζ U σ) (o : Cuts.Regular D) (q : Process D y i Q)
    (m : MeasurableSet T) (co : Curvature C R) (e : 0 < r) (f : r ≤ δ) (p : 0 < n) :
    bonus R n r δ * (occupied D y i 0 10).real T ≤
      debit B C δ * coverage D y i Q (trace φ ζ δ) +
      12 * extra B C δ r * (arrivals Q U + Q.real (excursion σ)) := by
  have := q.finite
  let H := toMeasurable Q (emergency U σ)
  let G := {z : Book | φ (origin z) ≤ 0}
  have s : MeasurableSet[available clockZero] G :=
    Process.known_start (measurableSet_le j.chart.continuous.measurable measurable_const) _
  have h : MeasurableSet H := measurableSet_toMeasurable ..
  have d : emergency U σ ⊆ H := subset_toMeasurable ..
  have v : Q.real H ≤ arrivals Q U + Q.real (excursion σ) := by
    rw [show Q.real H = Q.real (emergency U σ) from congrArg ENNReal.toReal
      (measure_toMeasurable ..)]
    exact measureReal_union_le _ _
  have t := k.account co e f p
  rw [trace_neg] at t
  have v₀ := (prices co j.one (e.trans_le f) e.le).2
  refine (both (j.account co e f p) t o q m (trace_meas j.chart.continuous _ _)
    (risk_meas j.chart.continuous _) (risk_meas k.chart.continuous _) v₀ s h ?_ ?_).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left v (mul_nonneg (by norm_num) v₀)) _)
  · filter_upwards [a.seen q j.chart.continuous] with z f
    exact fun w l => d (f w l)
  filter_upwards [a.neg.seen q k.chart.continuous] with z f
  intro w l
  have r₀ : 0 < φ (origin z) := lt_of_not_ge w
  exact d (f (neg_nonpos.mpr r₀.le) l)

end Touch
end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
