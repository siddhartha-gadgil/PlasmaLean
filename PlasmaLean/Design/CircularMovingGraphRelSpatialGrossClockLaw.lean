/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockContinuous

/-! # A superposition of spatial inventories with exact births and removals -/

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


/-- A single law on spatial trajectories. The starts are exactly the
initial inventory and the positive part of the local net source. The
ends are the terminal inventory and its negative part. Paths active at
a given time have the actual spatial law at that time. This assertion
concerns scalar space densities, not a lift to momentum space or a
prescription of a particular current. -/
structure SpatialLaw (D : Set Space) (ρ S : ℝ → Space → ℝ)
    {Y : Type} [MeasurableSpace Y] (μ : Measure Y) (B E : Y → ℝ) (X : Y → ℝ → Space) : Prop where
  accepted : Admitted D ρ S
  finite : IsFiniteMeasure μ
  birth : Measurable B
  stop : Measurable E
  joint : Measurable (fun p : ℝ × Y => X p.2 p.1)
  motion : ∀ y, Trajectory D (B y) (E y) (X y)
  starts : μ.map (fun y => (B y,X y (B y))) = live D ρ 0 + packet D S 0 10
  ends : μ.map (fun y => (E y,X y (E y))) = live D ρ 10 + packet D (-S) 0 10
  active : ∀ t ∈ I, ∀ U, MeasurableSet U →
    μ {y | B y ≤ t ∧ t ≤ E y ∧ X y t ∈ U} = stock D ρ t U

def Realized (D : Set Space) (ρ S : ℝ → Space → ℝ) : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (μ : Measure Y) (B E : Y → ℝ) (X : Y → ℝ → Space),
    SpatialLaw D ρ S μ B E X

theorem Admitted.realize (h : Admitted D ρ S) : Realized D ρ S := by
  obtain ⟨Y,σ,ν,Z,q,k⟩ := h.timed
  refine ⟨Y,σ,ν,fun y => (Z launch y).1,fun y => (Z finish y).1,
    fun y => positionAt (fun t => Z t y),h,q.finite,(q.meas launch).fst,(q.meas finish).fst,
    q.joint k,fun y => (k y).motion,?_,?_,fun t ht _ m => q.active ⟨t,ht⟩ m⟩
  · refine Eq.trans (Measure.map_congr ?_) ((q.law launch).trans (total_start D ρ S))
    exact ae_of_all _ fun y => Prod.ext rfl ((k y).waiting _ le_rfl)
  refine Eq.trans (Measure.map_congr ?_) ((q.law finish).trans (total_end D ρ S))
  exact ae_of_all _ fun y => Prod.ext rfl ((k y).removed _ le_rfl)

end Gross.Clock

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
