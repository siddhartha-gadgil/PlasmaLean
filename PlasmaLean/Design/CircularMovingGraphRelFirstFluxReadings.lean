/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxPrediction

/-! # Charge and kinetic geometry at each pressure face -/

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

open CoilControl.SmoothBoundary CurvedFace CoilControl.Newton Sheet
open MaxwellGroup.Kirchhoff Fields.QSRank
open scoped Interval

variable {D : Set Space} {t : ℝ}

namespace Surface

variable (b : Surface D) (a : Probes D) {p : Preparation} {c N : ℝ} (z : Zone p c N)

/-- These calibrated readings use the translated launch data only. -/
def chargeReading (k δ t : ℝ) :=
  Conduction.carrierSI * δ / k *
    (∑ i, charges 1 i * prediction a z i (fun _ => 1) t) / b.area

def powerReading (k δ t : ℝ) :=
  Fusion.keV * 10^20 * SI.light * δ / k *
    (∑ i, prediction a z i (shellK (masses i)) t) / b.area

theorem charge_limit (k δ : ℝ) :
    Tendsto (b.chargeReading a z k δ) (𝓝[>] 0) (𝓝 (charge z k δ)) := by
  have h := tendsto_finsetSum Finset.univ fun (i : Fin 6) _ =>
    (b.number_limit a z i).const_mul (charges 1 i)
  have r := (h.const_mul (Conduction.carrierSI * δ / k)).div_const b.area
  have e : (∑ i, charges 1 i * (b.area * (moment z i (fun _ => 1)/4))) =
      b.area * ((∑ i, charges 1 i * moment z i (fun _ => 1))/4) := by
    rw [Finset.sum_div,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e] at r
  have y (c x : ℝ) : c * (b.area * (x/4)) / b.area = c*x/4 := by
    field_simp [b.area_pos.ne']
  rw [y] at r
  exact r

theorem kinetic_limit (k δ : ℝ) :
    Tendsto (b.powerReading a z k δ) (𝓝[>] 0) (𝓝 (kinetic z k δ)) := by
  have h := tendsto_finsetSum Finset.univ fun (i : Fin 6) _ => b.power_limit a z i
  have r := (h.const_mul (Fusion.keV * 10^20 * SI.light * δ / k)).div_const b.area
  rw [← Finset.mul_sum,← Finset.sum_div] at r
  have y (c x : ℝ) : c * (b.area * (x/4)) / b.area = c*x/4 := by
    field_simp [b.area_pos.ne']
  rw [y] at r
  exact r

end Surface

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
