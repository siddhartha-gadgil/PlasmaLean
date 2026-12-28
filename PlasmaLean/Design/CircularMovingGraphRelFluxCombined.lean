/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFluxBalance

/-! # Joint accounting for material, radiation and the revised heat sink -/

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


namespace Grey


open Bath

namespace Medium

variable (m : Medium)

variable {a : Preparation} {c N t : ℝ} (x : Zone a c N)
open PhotonCost

/-- Excludes preparation losses and fusion yield. Includes instantaneous
material and photon stocks, the net radiative export to date, free–free
radiation and the adjusted residual cooling. -/
def accounted (b t : ℝ) (z : Space) :=
  material x t + m.mean b t z + m.exportDensity b 0 t z +
    (∫ s in (0:ℝ)..t, x.control.B s) +
    (∫ s in (0:ℝ)..t, x.control.C s - m.loss b s z)

theorem counted_once {S : ℝ → ℝ} {R L : ℝ} (r : Regime m S R L)
    (ht : t ∈ Icc (0:ℝ) 10) (z : Space) :
    m.accounted x (S 0) t z = material x t + channels x (S 0) t := by
  have sub : Icc (0:ℝ) t ⊆ Icc 0 10 := Icc_subset_Icc_right ht.2
  have i := (x.control.continuous_C.mono sub).intervalIntegrable_of_Icc (μ:=volume) ht.1
  have j := ((r.loss_cont z).mono sub).intervalIntegrable_of_Icc (μ:=volume) ht.1
  unfold accounted channels
  rw [intervalIntegral.integral_sub i j]
  linarith only [m.energy_prefix (S 0) ht.1 z]

/-- The enlarged preparation cost and the reduced-loss convention
both hold for the same photon field at every pulse time. -/
theorem combined {S : ℝ → ℝ} {R L : ℝ} (r : Regime m S R L)
    (ht : t ∈ Icc (0:ℝ) 10) (z : Space) :
    m.accounted x (S 0) t z + (50 - x.thermal 0) = 50 + S 0 + Rel.Q*x.s.burn t ∧
    m.accounted x (S 0) t z + reduced x (S 0) = 50 + Rel.Q*x.s.burn t := by
  rw [m.counted_once x r ht]
  exact (prefix_balance x ht (S 0)).symm

end Medium

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
