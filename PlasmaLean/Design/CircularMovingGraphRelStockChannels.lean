/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStockReadings

/-! # The four physical measurements on the protected core -/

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

variable (p : 0 < Λ) (sub : D ⊆ quietCore d.v (SI.light*Λ))
    (hc : P.c = c) (hq : P.q = 0.01)

include p sub

theorem material_reading (ht : t ∈ Retain.I) :
    (∫ z in D, cellKinetic (Operation.restore r.cells t z)) =
      volume.real D * material x t := by
  rw [read_cell r p sub ht,kinetic_at x ht,one_mul]

theorem free_reading (ht : t ∈ Retain.I) :
    cumulative r.cells (Operation.radiation d.a.p) D t =
      volume.real D * ∫ w in (0:ℝ)..t, x.control.B w := by
  apply read_total r p sub ht
  intro w hw
  exact (Operation.reference_rad (inventory x) hw).trans (one_mul _)

include hc hq

theorem cooling_reading (ht : t ∈ Retain.I) :
    cumulative r.cells (Operation.extracted d.a.p P) D t =
      volume.real D * ∫ w in (0:ℝ)..t, x.control.C w := by
  apply read_total r p sub ht
  intro w hw
  exact (Operation.reference_extracted (inventory x) hc hq hw).trans (one_mul _)

theorem count_reading (ht : t ∈ Retain.I) :
    cumulative r.cells (Operation.events d.a.p P) D t =
      volume.real D * x.s.burn t := by
  rw [x.s.events ht]
  apply read_total r p sub ht
  intro w hw
  exact (Operation.reference_events (inventory x) hc hq hw).trans (one_mul _)

end PhotonCost

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
