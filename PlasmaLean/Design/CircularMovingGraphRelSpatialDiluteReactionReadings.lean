/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteReactionLaw

/-! # Microscopic evaluation of all local powers in the diluted device -/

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
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute


open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace ReactionLaw

variable {k : ℝ} (b : Calibrated) (P : Parameters) (u : Cell)

open PlasmaLean.Contract

/-- Fusion energy, fast energy given up at conversion, emitted power and
the sum of fuel kinetic energy and controller extraction, all in W/m³. -/
def readings (k : ℝ) (b : Calibrated) (P : Parameters) (f : ℝ → Space → Phase) :
    SI.Powers where
  release t x := 10^20 * Fusion.fusionEnergy * (gate k b (f t x) * score P 1 (f t x))
  alpha t x := 10^20 * Fusion.keV * (gate k b (f t x) *
    (transfer k * moment (f t x) (shellK Collision.A)))
  rad t x := 10^20 * Fusion.keV * (gate k b (f t x) * emission (f t x))
  sink t x := 10^20 * Fusion.keV * (gate k b (f t x) *
    (score P Operation.fuelK (f t x) + (removed k b P (f t x) - emission (f t x))))

def distribution (k : ℝ) (v : ℝ → Space → Cell) (t : ℝ) (x : Space) : Phase :=
  population k (Operation.restore v (t/k) (back k x))

def power (k : ℝ) (o : SI.Powers) : SI.Powers where
  release := channel k (k⁻¹^2) o.release
  alpha := channel k (k⁻¹^2) o.alpha
  rad := channel k (k⁻¹^2) o.rad
  sink := channel k (k⁻¹^2) o.sink

theorem readings_eq (q : 0 < k) (v : ℝ → Space → Cell) :
    readings k b P (distribution k v) = power k (Operation.powers b P v) := by
  dsimp only [readings,power,Operation.powers]
  congr 1
  · funext t x
    rw [distribution,gate_eq _ _ q,pair,channel,smul_eq_mul,Operation.events]
    ring
  · funext t x
    rw [distribution,gate_eq _ _ q,moment_eq,transfer,channel,smul_eq_mul,
      Operation.power,Operation.deposit_formula]
    ring
  · funext t x
    rw [distribution,gate_eq _ _ q,emission_eq _ q,channel,smul_eq_mul,Operation.power,
      Operation.radiation]
    ring
  · funext t x
    rw [distribution,gate_eq _ _ q,pair,removed_eq _ _ _ q,emission_eq _ q,
      channel,smul_eq_mul,Pi.add_apply,Pi.add_apply,Operation.power,Operation.power,
      Operation.lossK,Operation.extracted,Operation.removed,rawLoss,Operation.radiation]
    ring

end ReactionLaw

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
