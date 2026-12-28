/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelOnsetScenarios
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockQuiet

/-! # All six measured kinetic stocks at each pulse time -/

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


theorem heat_at {a : Preparation} {c N : ℝ} (x : Zone a c N)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 10) :
    cellHeat ((inventory x).cell t) = N * x.thermal t := by
  have e (i : Fin 4) : (∫ p, (inventory x).cell t (i.castSucc.castSucc,p) *
      shellK (masses i.castSucc.castSucc) p) =
      N * ∫ p, shellK (masses i.castSucc.castSucc) p ∂speciesLaw x i.castSucc.castSucc t :=
    (inventory x).test ht _ _ (kinetic_meas _)
  rw [cellHeat,← x.thermal_moment ht]
  simp only [e,Fin.sum_univ_succ]
  change N * (∫ p, shellK Collision.D p ∂x.deuterons t) +
    (N * (∫ p, shellK Collision.T p ∂x.tritons t) +
    (N * (∫ p, shellK (restEnergy Bosch.electron) p ∂x.electronFlow t) +
    (N * (∫ p, shellK Collision.A p ∂x.slow t) + 0))) = _
  ring

/-- The moment of the physical six-species distribution has no
thermal closure approximation. Fast helium and free neutrons enter
separately and their stocks may be nonzero. -/
theorem kinetic_at {a : Preparation} {c N : ℝ} (x : Zone a c N)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 10) :
    cellKinetic ((inventory x).cell t) = N * material x t := by
  have e (i : Fin 6) :
      (∫ p, (inventory x).cell t (i,p) * shellK (masses i) p) =
      N * ∫ p, shellK (masses i) p ∂speciesLaw x i t :=
    (inventory x).test ht _ _ (kinetic_meas _)
  unfold cellKinetic
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
  change cellHeat ((inventory x).cell t) +
    (∫ p, (inventory x).cell t (4,p) * shellK (masses 4) p) +
    (∫ p, (inventory x).cell t (5,p) * shellK (masses 5) p) = _
  rw [heat_at x ht,e 4,e 5,material,mul_add,mul_add]
  rfl

end PhotonCost

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
