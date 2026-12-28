/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialPhotonCostCells

/-! # Identification of the measured SI thermal energy at launch -/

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


open Cuts.PhaseMoment

/-- Equality of kinetic-energy readings uses the actual observed
densities and their physical SI weights. -/
theorem measured_lab {W : Set Space} {s : SI.System W} {u : ℝ → Space → Cell}
    {b : Calibrated} {P : Parameters} (d : Spatial.Thermal s b P u) (t : ℝ) (z : Space) :
    s.lab t z = 10^20 * Fusion.keV * cellHeat (Operation.restore u t z) := by
  simp only [SI.System.lab,Finset.sum_apply,cellHeat,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Capped.moment,PhaseMoment.mean,PhaseMoment.cap,← integral_indicator measurableSet_ball,
    ← integral_const_mul]
  have e : SI.rest i = masses i.castSucc.castSucc := by fin_cases i <;> rfl
  apply integral_congr_ae
  filter_upwards [d.density i t z] with p h
  have q : SI.kinetic i p = Fusion.keV * shellK (masses i.castSucc.castSucc) p := by
    rw [SI.kinetic,e]
    rfl
  change _ = 10^20 * Fusion.keV * (u t (SI.light⁻¹ • z) _ * _)
  by_cases a : p ∈ ball (0:Space) (s.u i).R
  · rw [indicator_of_mem a] at h ⊢
    rw [Cuts.part,q,← h]
    ring
  rw [indicator_of_notMem a] at h ⊢
  rw [mul_assoc,mul_left_comm Fusion.keV,← mul_assoc _ _ (shellK _ p)]
  linear_combination -Fusion.keV * shellK (masses i.castSucc.castSucc) p * h

end PhotonCost
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
