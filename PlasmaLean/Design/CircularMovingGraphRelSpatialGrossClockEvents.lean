/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockStops

/-! # Actual inventories as time slices of the clock measures -/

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


theorem packet_empty (D : Set Space) (S : ℝ → Space → ℝ) (a : ℝ) :
    packet D S a a = 0 := by simp [packet,slab]

theorem packet_slice (D : Set Space) (S : ℝ → Space → ℝ)
    (a b t : ℝ) (U : Set Space) :
    packet D S a b ({t} ×ˢ U) = 0 := by
  apply withDensity_absolutelyContinuous _ _
  rw [slab,Measure.prod_prod]
  simp

theorem total_start (D : Set Space) (ρ S : ℝ → Space → ℝ) :
    Clock.total D ρ S launch = live D ρ 0 + packet D S 0 10 := by
  simp only [Clock.total,launch,packet_empty,add_zero]

theorem total_end (D : Set Space) (ρ S : ℝ → Space → ℝ) :
    Clock.total D ρ S finish = live D ρ 10 + packet D (-S) 0 10 := by
  simp only [Clock.total,finish,packet_empty,add_zero]

theorem live_slice (D : Set Space) (ρ : ℝ → Space → ℝ)
    (t : ℝ) {U : Set Space} (m : MeasurableSet U) :
    live D ρ t ({t} ×ˢ U) = stock D ρ t U := by
  rw [live,Measure.map_apply (show Measurable (fun x : Space => (t,x)) by fun_prop)
    ((measurableSet_singleton _).prod m)]
  simp

theorem total_slice (D : Set Space) (ρ S : ℝ → Space → ℝ)
    (t : Time) {U : Set Space} (m : MeasurableSet U) :
    Clock.total D ρ S t ({t.val} ×ˢ U) = stock D ρ t.val U := by
  simp only [Clock.total,add_apply,packet_slice,live_slice _ _ _ m,add_zero]

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {Z : Time → Y → ℝ × Space}


/-- The law of every active time slice, including both endpoints.
No simultaneous choice of representatives of the density is used. -/
theorem Coupled.active (h : Coupled D ρ S μ Z)
    (t : Time) {U : Set Space} (m : MeasurableSet U) :
    μ {y | (Z launch y).1 ≤ t.val ∧ t.val ≤ (Z finish y).1 ∧
      positionAt (fun u => Z u y) t.val ∈ U} = stock D ρ t.val U := by
  rw [← total_slice D ρ S t m,← h.law t,Measure.map_apply (h.meas t)
    ((measurableSet_singleton _).prod m)]
  apply measure_congr
  filter_upwards [h.timed] with y hy
  simp only [mem_preimage,mem_prod,mem_singleton_iff,positionAt,fit_val,
    (hy.active t),and_assoc]

end Gross.Clock

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
