/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStockMeter
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityCount

/-! # Separate the heated and unheated contributions to one reaction meter -/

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


namespace PhotonCost
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic Column MaxwellGroup


open Conduction
variable {τ b c ε Λ tol t : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {P : Parameters} {P₀ R N Q L C : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol)
    {D : Set Space}

/-- The detector can be partitioned before or after time integration.
In particular this uses no time-independent exceptional set. -/
theorem split (ht : t ∈ Retain.I) (bd : Bornology.IsBounded D)
    {S : Set Space} (m : MeasurableSet S) (sub : S ⊆ D) :
    let f := Operation.events d.a.p P
    cumulative r.cells f D t = cumulative r.cells f S t + cumulative r.cells f (D \ S) t := by
  intro f
  have i (U) (s : U ⊆ D) := Stability.count_int (b:=d.a.p) (Distributed.cells r).si
    (show volume U ≠ ⊤ from (bd.subset s).measure_lt_top.ne) ht
  change (∫ w in (0:ℝ)..t, Stability.count d.a.p P (Operation.restore r.cells) D w) =
    (∫ w in (0:ℝ)..t, Stability.count d.a.p P (Operation.restore r.cells) S w) +
     ∫ w in (0:ℝ)..t, Stability.count d.a.p P (Operation.restore r.cells) (D \ S) w
  rw [← intervalIntegral.integral_add (i S sub).1 (i _ sdiff_subset).1]
  apply intervalIntegral.integral_congr
  intro w _
  dsimp only [Stability.count]
  rw [setIntegral_sdiff m ((i D subset_rfl).2 w) sub]
  ring

theorem cumulative_pos (ht : t ∈ Retain.I) :
    0 ≤ cumulative r.cells (Operation.events d.a.p P) D t := by
  apply intervalIntegral.integral_nonneg ht.1
  intro w _
  apply integral_nonneg
  intro z
  exact (Operation.event_bound d.a.p ((Distributed.cells r).si.packed w z)).1

end PhotonCost

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
