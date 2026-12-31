/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallTouchAccount

/-! # Measured time spent in a phase region -/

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

theorem mark_le {X : Type*} {T : Set X} {H : Set Book} {x : X}
    (w : x ∈ T → Z ∈ H) : flag T x ≤ flag H Z := by
  by_cases j : x ∈ T
  · rw [flag, indicator_of_mem j,flag,indicator_of_mem (w j)]
  rw [flag, indicator_of_notMem j]
  exact flag_nonneg ..

theorem flag_meas {X : Type*} [MeasurableSpace X] {U : Set X} (e : MeasurableSet U) :
    Measurable (flag U) := measurable_const.indicator e

theorem flag_int {X : Type*} [MeasurableSpace X] {m : Measure X}
    [IsFiniteMeasure m] {U : Set X} (e : MeasurableSet U) :
    Integrable (flag U) m := (integrable_const _).indicator e

theorem flag_mean {X : Type*} [MeasurableSpace X] {m : Measure X}
    {U : Set X} (e : MeasurableSet U) : (∫ x, flag U x ∂m) = m.real U :=
  integral_indicator_one e

def span (g : Kinetic.State → ℝ) (z : Book) :=
  ∫ t in lived z, g (travel z t)

theorem span_int (q : Process D y i Q)
    (h : Measurable g) (k : Integrable g (occupied D y i 0 10)) :
    Integrable (span g) Q := by
  refine (Maximal.along_int q h k).congr ?_
  filter_upwards [q.support] with z j
  rw [span, along, inter_eq_self_of_subset_right j]

def site (V : Set Space) := {z : Kinetic.State | z.2.1 ∈ V}

def atStamp (V : Set Space) (t : Stamp) := {z : Book | (z t).2.1 ∈ V}

theorem site_meas (h : MeasurableSet V) : MeasurableSet (site V) := measurable_snd.fst h

theorem stamp_meas (h : MeasurableSet V) (t : Stamp) : MeasurableSet (atStamp V t) :=
  (measurable_pi_apply t).snd.fst h

theorem site_flag (V : Set Space) (z : Kinetic.State) :
    flag (site V) z = flag V z.2.1 := by
  by_cases e : z.2.1 ∈ V <;> simp [site,flag,e]

theorem stamp_flag (V : Set Space) (t : Stamp) (z : Book) :
    flag (atStamp V t) z = flag V (z t).2.1 := by
  by_cases e : (z t).2.1 ∈ V <;> simp [atStamp,flag,e]

end Touch
end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
