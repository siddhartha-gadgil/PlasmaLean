/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxLaunch

/-! # Summing all six outward launch coefficients -/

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

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

variable {a : Preparation} {c N : ℝ} (z : Zone a c N)

def moment (i : Fin 6) (w : Space → ℝ) :=
  ∫ x, w x * speed (masses i) x ∂initialLaw z i

theorem unit_moment (i : Fin 6) : moment z i (fun _ => 1) =
    number (initialLaw z i) (masses i) := by
  simp [moment,number]

theorem charge_sum :
    (∑ i, charges 1 i * moment z i (fun _ => 1)) = -excess z := by
  simp only [Fin.sum_univ_succ,unit_moment]
  change 1 * number (z.deuterons 0) Collision.D + (1 * number (z.tritons 0) Collision.T +
    (-1 * number (z.electronFlow 0) (restEnergy Bosch.electron) +
    (2*1 * number (initialLaw z 3) Collision.A + (2*1 * number (initialLaw z 4) Collision.A +
    (0 * number (initialLaw z 5) Collision.N + 0))))) = _
  rw [(empty z).1,(empty z).2.1]
  simp only [excess,number,integral_zero_measure]
  ring

theorem kinetic_sum :
    (∑ i, moment z i (shellK (masses i))) = matter z := by
  have i (j : Fin 6) : moment z j (shellK (masses j)) = power (initialLaw z j) (masses j) :=
    rfl
  simp only [Fin.sum_univ_succ,i]
  change power (z.deuterons 0) Collision.D + (power (z.tritons 0) Collision.T +
    (power (z.electronFlow 0) (restEnergy Bosch.electron) +
    (power (initialLaw z 3) Collision.A + (power (initialLaw z 4) Collision.A +
    (power (initialLaw z 5) Collision.N + 0))))) = _
  rw [(empty z).1,(empty z).2.1,(empty z).2.2]
  simp only [matter,power,integral_zero_measure]
  ring

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
