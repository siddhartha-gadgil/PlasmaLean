/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockLifetime

/-! # Waiting before birth and freezing at the removal location -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Clock
open scoped Interval
open Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}


theorem Before.stopped (h : Before x y) (e : y.1 = x.1) : y.2 = x.2 := by
  have j : dist x.2 y.2 ≤ 0 := by simpa only [e,sub_self,mul_zero] using
    (show dist x.2 y.2 ≤ SI.light * (y.1-x.1) from h)
  exact (dist_le_zero.mp j).symm

variable {D : Set Space} {γ : Time → ℝ × Space}

/-- A causal path in the observation region with its birth time and
removal time. Motion is constant outside the active time interval,
including paths assigned zero duration. -/
structure Trajectory (D : Set Space) (b d : ℝ) (X : ℝ → Space) : Prop where
  first : b ∈ I
  last : d ∈ I
  order : b ≤ d
  stays : ∀ t, X t ∈ closure D
  speed : ∀ s t : ℝ, s ≤ t → dist (X s) (X t) ≤ SI.light * (t-s)
  waiting : ∀ s, s ≤ b → X s = X b
  removed : ∀ t, d ≤ t → X t = X d

theorem Timed.first (h : Timed D γ) : (γ launch).1 ∈ I := (h.chain.1 _).1

theorem Timed.last (h : Timed D γ) : (γ finish).1 ∈ I := (h.chain.1 _).1

theorem Timed.waiting (h : Timed D γ) (s : ℝ) (p : s ≤ (γ launch).1) :
    positionAt γ s = (γ launch).2 := by
  have m : (fit s).val ≤ (γ launch).1 :=
    (min_le_right _ _).trans (max_le h.first.1 p)
  have o := h.chain.2 launch (fit s) (fit s).property.1
  apply Before.stopped o
  exact le_antisymm ((h.exact (fit s)).1.trans (max_eq_left m).le) (Before.time o)

theorem Timed.removed (h : Timed D γ) (t : ℝ) (p : (γ finish).1 ≤ t) :
    positionAt γ t = (γ finish).2 := by
  have m : (γ finish).1 ≤ (fit t).val :=
    le_min h.last.2 (p.trans (le_max_right _ _))
  have o := h.chain.2 (fit t) finish (fit t).property.2
  symm
  apply Before.stopped o
  exact le_antisymm ((min_eq_left m).ge.trans (h.exact (fit t)).2) (Before.time o)

theorem Timed.motion (h : Timed D γ) :
    Trajectory D (γ launch).1 (γ finish).1 (positionAt γ) :=
  ⟨h.first,h.last,Before.time (h.chain.2 launch finish launch.property.2),
    fun _ => (h.chain.1 _).2,h.speed,
    fun s hs => (h.waiting s hs).trans (h.waiting _ le_rfl).symm,
    fun t ht => (h.removed t ht).trans (h.removed _ le_rfl).symm⟩

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {Z : Time → Y → ℝ × Space}


variable {ρ S : ℝ → Space → ℝ}

theorem Coupled.timed (h : Coupled D ρ S μ Z) :
    ∀ᵐ y ∂μ, Timed D (fun t => Z t y) := h.exact.mono fun y hy => ⟨h.ordered y,hy⟩

end Gross.Clock

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
