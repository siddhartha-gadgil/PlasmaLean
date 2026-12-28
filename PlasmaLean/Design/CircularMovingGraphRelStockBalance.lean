/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStockChannels

/-! # The measured six-species energy balance with the physical mass defect -/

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

/-- Release is the physical mass defect times the number of activated
events, including the gate on the actual six distributions. All terms
are in joules after the common conversion by 10^20 times one keV. -/
theorem kinetic_balance (p : 0 < Λ) (sub : D ⊆ quietCore d.v (SI.light*Λ))
    (hc : P.c = c) (hq : P.q = 0.01) (ht : t ∈ Retain.I) :
    (∫ z in D, cellKinetic (Operation.restore r.cells t z)) +
        cumulative r.cells (Operation.radiation d.a.p) D t +
        cumulative r.cells (Operation.extracted d.a.p P) D t +
        volume.real D * (50 - x.thermal 0) =
      volume.real D * 50 + Rel.Q * cumulative r.cells (Operation.events d.a.p P) D t := by
  rw [material_reading r p sub ht,free_reading r p sub ht,cooling_reading r p sub hc hq ht,
    count_reading r p sub hc hq ht]
  have v := congrArg (volume.real D * ·) (prefix_balance x ht 0).2
  unfold channels at v
  linarith only [v]

/-- The measured thermal and fast stocks, integrated free–free
radiation and cumulative exhaust after the net loss to photons has
been subtracted. This part is the same in the two launches. -/
def materialSide (u : ℝ → Space → Cell) (b : Calibrated) (P : Parameters)
    (m : Grey.Medium) (D : Set Space) (q t : ℝ) :=
  (∫ z in D, cellKinetic (Operation.restore u t z)) +
  cumulative u (Operation.radiation b) D t +
  (cumulative u (Operation.extracted b P) D t - ∫ z in D, ∫ s in (0:ℝ)..t, m.loss q s z)

end PhotonCost

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
