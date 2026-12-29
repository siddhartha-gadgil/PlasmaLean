/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteReactionNominal
public import PlasmaLean.Design.CircularMovingGraphRelOperationReference
public import PlasmaLean.Design.CircularMovingGraphRelGyroCooling
public import PlasmaLean.Design.CircularMovingGraphRelGyroBook

/-! # A loss allowance for the actual saturated heat controller -/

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


open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace Cooling

variable {a : Preparation} {c N t : ℝ} {P : Parameters} {z : Zone a c N}
    {p : Inventory z} {b : Calibrated} {u : Cell} {ℓ : ℝ}

/-- Excess before the controller responds, in units of 10²⁰ keV per m³
per second. -/
def excess (b : Calibrated) (P : Parameters) (u : Cell) :=
  rawDeposit u - (b.high.energy-b.low.energy)/18 * rawPressure b P u - rawRadiation u

/-- Extra power loss is charged before measuring the controller response. -/
def controller (b : Calibrated) (P : Parameters) (u : Cell) (ℓ : ℝ) :=
  (excess b P u - ℓ) * smoothTransition (excess b P u - ℓ)

def removed (b : Calibrated) (P : Parameters) (u : Cell) (ℓ : ℝ) :=
  rawRadiation u + ℓ + controller b P u ℓ

theorem nominal (b : Calibrated) (P : Parameters) (u : Cell) :
    removed b P u 0 = rawRemoved b P u := by
  simp only [removed,controller,excess,rawRemoved,cooling,sub_zero,add_zero]

theorem abundance (h : t ∈ Icc (0:ℝ) 10) :
    7.929 < z.control.N * z.control.C t := by
  have q := Gyro.cooling_floor z.control h
  have r := z.control.density.1
  nlinarith only [q,r]

theorem reference (p : Inventory z) (hc : P.c = c) (hq : P.q = 0.01)
    (h : t ∈ Icc (0:ℝ) 10) :
    rawGate a.p (p.cell t) = 1 ∧ excess a.p P (p.cell t) = N * z.control.C t ∧
      7.929 < excess a.p P (p.cell t) := by
  have j : Measurements z (p.cell t) t := p.test h
  have e : excess a.p P (p.cell t) = N * z.control.C t := by
    rw [excess,j.deposit h,j.pressure (p.rawScore h hc hq _) (p.rawScore h hc hq _) h,
      j.radiation h]
    rw [show z.control.C t = z.control.power t - z.control.B t from by
      linarith only [(z.control.switch h).2]]
    change _ = N * (z.control.heat t -
      (a.p.high.energy-a.p.low.energy)/18*z.control.G t - z.control.B t)
    ring
  exact ⟨j.gate h,e,e.symm ▸ (show 7.929 < N * z.control.C t from abundance (z:=z) h)⟩

end Cooling

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
