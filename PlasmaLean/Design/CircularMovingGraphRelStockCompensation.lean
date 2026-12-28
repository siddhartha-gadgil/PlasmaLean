/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStockBalance

/-! # A common energy formula with exact radiation compensation -/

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

open Grey

/-- The physical readout sums the six kinetic stocks, free–free losses,
controlled exhaust, photon stock and signed transport across the boundary.
The mismatch of launch intensity b from q is covered by a signed input. -/
def readout (u : ℝ → Space → Cell) (a : Calibrated) (P : Parameters)
    (m : Medium) (D : Set Space) (q b t : ℝ) :=
  materialSide u a P m D q t + (∫ z in D, m.mean b t z) + m.outward D b 0 t

/-- A change in the initial occupation changes the net photon loss. -/
def lossChange (m : Medium) (D : Set Space) (q b t : ℝ) :=
  (∫ z in D, ∫ s in (0:ℝ)..t, m.loss b s z) - ∫ z in D, ∫ s in (0:ℝ)..t, m.loss q s z

theorem observed_balance (p : 0 < Λ) (sub : D ⊆ quietCore d.v (SI.light*Λ))
    (hc : P.c = c) (hq : P.q = 0.01) (md : MeasurableSet D) (bd : Bornology.IsBounded D)
    (ht : t ∈ Retain.I) (m : Medium) (q b : ℝ) :
    readout r.cells d.a.p P m D q b t + volume.real D * (50 - x.thermal 0) =
      volume.real D * (50 + b) + Rel.Q * cumulative r.cells (Operation.events d.a.p P) D t +
        lossChange m D q b t := by
  unfold readout materialSide lossChange
  linarith only [kinetic_balance r p sub hc hq ht, m.volume_prefix md bd b ht.1]

theorem compensation (bd : Bornology.IsBounded D) (ht : t ∈ Retain.I)
    (m : Medium) (q : ℝ) :
    lossChange m D q 0 t = ∫ z in D, m.energyBoost q t z := by
  simp_rw [m.integral_boost q ht.1]
  rw [integral_sub (m.spent_integrable bd 0 ht.1) (m.spent_integrable bd q ht.1)]
  rfl

end PhotonCost

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
