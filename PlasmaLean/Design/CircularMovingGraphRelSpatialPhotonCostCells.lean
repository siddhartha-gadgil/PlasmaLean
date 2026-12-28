/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticTube
public import PlasmaLean.Design.CircularMovingGraphRelStationaryEnergy

/-! # Launch kinetic cost in every collar cell -/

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


/-- Sum the physical kinetic energies of fuel, electrons and thermal
ash in units of one keV times the nominal core electron density. -/
def cellHeat (u : Cell) : ℝ :=
  ∑ i : Fin 4, ∫ p, u (i.castSucc.castSucc,p) * shellK (masses i.castSucc.castSucc) p

theorem cellHeat_same {u v : Cell} (e : Perturb.Same u v) : cellHeat u = cellHeat v :=
  Finset.sum_congr rfl fun i _ => e.kinetic i.castSucc.castSucc

theorem cellHeat_zero : cellHeat 0 = 0 := by
  unfold cellHeat
  apply Finset.sum_eq_zero
  intro i _
  apply integral_eq_zero_of_ae
  filter_upwards [species_ae (Lp.coeFn_zero ℝ 1 Species.μ) i.castSucc.castSucc] with p hp
  rw [hp,Pi.zero_apply,zero_mul]
  rfl

/-- Convert the measured momentum densities to their exact zone
thermal inventories. Both fast species have zero launch stock. -/
theorem cellHeat_inventory {a : Preparation} {c N : ℝ} (x : Zone a c N) :
    cellHeat ((inventory x).cell 0) = N * x.thermal 0 := by
  have z : (0:ℝ) ∈ Icc 0 10 := by norm_num
  have e (i : Fin 4) : (∫ p, (inventory x).cell 0 (i.castSucc.castSucc,p) *
      shellK (masses i.castSucc.castSucc) p) =
      N * ∫ p, shellK (masses i.castSucc.castSucc) p ∂speciesLaw x i.castSucc.castSucc 0 :=
    (inventory x).test z _ _ (kinetic_meas _)
  rw [cellHeat,← x.thermal_moment z]
  simp only [e,Fin.sum_univ_succ]
  change N * (∫ p, shellK Collision.D p ∂x.deuterons 0) +
    (N * (∫ p, shellK Collision.T p ∂x.tritons 0) +
    (N * (∫ p, shellK (restEnergy Bosch.electron) p ∂x.electronFlow 0) +
    (N * (∫ p, shellK Collision.A p ∂x.slow 0) + 0))) = _
  ring

end PhotonCost
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
