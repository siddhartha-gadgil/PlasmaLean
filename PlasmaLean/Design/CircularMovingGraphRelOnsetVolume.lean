/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelOnsetHeat

/-! # Light, material and external heat on a control volume -/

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
    {D : Set Space}

/-- The photon stock and transport both come from the empty launch.
The comparison scalar q enters only the choice of exhaust. -/
def assistedEnergy (D : Set Space) (q t : ℝ) :=
  volume.real D * (material x t + (∫ s in (0:ℝ)..t, x.control.B s)) +
    (∫ z in D, m.mean 0 t z) + m.outward D 0 0 t +
    (∫ z in D, ∫ s in (0:ℝ)..t, x.control.C s - m.loss q s z)

theorem boost_volume (r : Regime m S R L) (md : MeasurableSet D) (bd : Bornology.IsBounded D)
    (ht : t ∈ Icc (0:ℝ) 10) :
    m.assistedEnergy x D (S 0) t + volume.real D * (50 - x.thermal 0) =
      volume.real D * (50 + Rel.Q*x.s.burn t) + ∫ z in D, m.energyBoost (S 0) t z := by
  have a := (m.volume_combined x r md bd ht).1
  unfold totalEnergy at a
  unfold assistedEnergy
  simp_rw [m.integral_boost _ ht.1]
  rw [integral_sub (m.spent_integrable bd 0 ht.1) (m.spent_integrable bd (S 0) ht.1)]
  linarith only [a,m.volume_prefix md bd 0 ht.1,m.volume_prefix md bd (S 0) ht.1]

end Medium

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
