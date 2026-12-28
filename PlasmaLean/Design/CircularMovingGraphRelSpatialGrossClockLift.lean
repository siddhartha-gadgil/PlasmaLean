/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockFlow

/-! # Clock increments from the active balance -/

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

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}


variable {f : ℝ × Space → ℝ}

theorem Window.live (w : Window D W A J) (h : Channel W M ρ S J) (t : Time) :
    Held (box D) (Clock.live D ρ t.val) :=
  live_held w.reg t.property (h.density _ t.property).1
    (ae_restrict_of_ae_restrict_of_subset w.sub (h.density _ t.property).2)

theorem Window.held (w : Window D W A J) (h : Channel W M ρ S J) (t : Time) :
    Held (box D) (Clock.total D ρ S t) :=
  ((w.live h t).add ((w.rates h).neg.held launch.property t.property)).add
    ((w.rates h).held t.property finish.property)

theorem Window.evaluate (w : Window D W A J) (h : Channel W M ρ S J)
    (t : Time) (c : Continuous f) :
    ∫ z, f z ∂Clock.total D ρ S t = value D f ρ t.val +
      (∫ u in 0..t.val, value D f (gain (-S)) u) +
      ∫ u in t.val..10, value D f (gain S) u := by
  have a : (0:ℝ) ∈ I := launch.property
  have b : (10:ℝ) ∈ I := finish.property
  have p := w.live h t
  have q := (w.rates h).neg.held a t.property
  have r := (w.rates h).held t.property b
  have k := box_compact w.reg
  rw [Clock.total,integral_add_measure ((p.add q).int k c) (r.int k c),
    integral_add_measure (p.int k c) (q.int k c),
    (w.rates h).neg.integral a t.property t.property.1 c,
    (w.rates h).integral t.property b t.property.2 c,live_integral (h.density _ t.property).1 _ c]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset w.sub
    (h.speed _ t.property)] with x hx
  exact nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hx) light_pos

theorem Window.increment (w : Window D W A J) (h : Channel W M ρ S J)
    (s t : Time) (l : s ≤ t) (c : Continuous f) :
    (∫ z, f z ∂Clock.total D ρ S t) - (∫ z, f z ∂Clock.total D ρ S s) =
    value D f ρ t.val - value D f ρ s.val - ∫ u in s.val..t.val, value D f S u := by
  have r := w.rates h
  have a : (0:ℝ) ∈ I := launch.property
  have b : (10:ℝ) ∈ I := finish.property
  rw [w.evaluate h t c,w.evaluate h s c]
  linarith only [r.signed s.property t.property l c,
    intervalIntegral.integral_add_adjacent_intervals (r.neg.int a s.property s.property.1 c)
      (r.neg.int s.property t.property l c),
    intervalIntegral.integral_add_adjacent_intervals (r.int s.property t.property l c)
      (r.int t.property b t.property.2 c)]

end Gross.Clock

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
