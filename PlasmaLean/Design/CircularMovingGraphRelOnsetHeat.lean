/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelOnsetGain

/-! # Keeping the same material trajectory on an empty launch -/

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

open PhotonCost

variable {a : Preparation} {c N t : ℝ} (x : Zone a c N) {S : ℝ → ℝ} {R L : ℝ}

theorem integral_boost (q : ℝ) (ht : 0 ≤ t) (z : Space) :
    m.energyBoost q t z =
    (∫ s in (0:ℝ)..t, m.loss 0 s z) - ∫ s in (0:ℝ)..t, m.loss q s z := by
  have i (b) : Continuous (fun s => m.loss b s z) :=
    (m.continuous_loss b).comp (continuous_id.prodMk continuous_const)
  exact intervalIntegral.integral_sub
    ((i 0).continuousOn.intervalIntegrable_of_Icc ht)
    ((i q).continuousOn.intervalIntegrable_of_Icc ht)

/-- The preparation cost and the controlled exhaust use the original
50-keV budget. All additional input appears as absorbed power. -/
theorem boost_balance (r : Regime m S R L) (ht : t ∈ Icc (0:ℝ) 10) (z : Space) :
    material x t + m.mean 0 t z + m.exportDensity 0 0 t z +
      (∫ s in (0:ℝ)..t, x.control.B s) +
      (∫ s in (0:ℝ)..t, x.control.C s - m.loss (S 0) s z) +
      (50 - x.thermal 0) = 50 + Rel.Q*x.s.burn t + m.energyBoost (S 0) t z := by
  have a := (m.combined x r ht z).1
  unfold accounted at a
  rw [m.integral_boost _ ht.1]
  linarith only [a,m.energy_prefix (S 0) ht.1 z,m.energy_prefix 0 ht.1 z]

end Medium

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
