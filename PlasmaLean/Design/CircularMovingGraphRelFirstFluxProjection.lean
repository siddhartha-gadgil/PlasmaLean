/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxSymmetry

/-! # The signed and kinetic launch coefficients in any unit direction -/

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

theorem unit_quarter (i : Fin 6) {n : Space} (p : ‖n‖ = 1) :
    half (initialLaw z i) (masses i) (fun _ => 1) n = moment z i (fun _ => 1) / 4 := by
  let : IsFiniteMeasure (initialLaw z i) := (launch z i).finite
  exact launch_quarter z i p (fun _ _ => rfl) measurable_const (integrable_const _)

theorem kinetic_quarter (i : Fin 6) {n : Space} (p : ‖n‖ = 1) :
    half (initialLaw z i) (masses i) (shellK (masses i)) n =
      moment z i (shellK (masses i)) / 4 := by
  let : IsFiniteMeasure (initialLaw z i) := (launch z i).finite
  have m := (shellK_smooth (masses_pos i)).continuous.measurable
  apply launch_quarter z i p _ m
  · apply Integrable.of_bound m.aestronglyMeasurable 200
    exact (launch z i).cut.mono fun x u => (Real.norm_of_nonneg (shellK_nonneg _ x)).trans_le u
  intro e x
  simp only [shellK,e.norm_map]

theorem signed_projection (k δ : ℝ) {n : Space} (p : ‖n‖ = 1) :
    Conduction.carrierSI * δ / k * (∑ i, charges 1 i *
      half (initialLaw z i) (masses i) (fun _ => 1) n) = charge z k δ := by
  simp only [unit_quarter z _ p,charge,← mul_div_assoc,← Finset.sum_div]

theorem kinetic_projection (k δ : ℝ) {n : Space} (p : ‖n‖ = 1) :
    Fusion.keV * 10^20 * SI.light * δ / k *
      (∑ i, half (initialLaw z i) (masses i) (shellK (masses i)) n) = kinetic z k δ := by
  simp only [kinetic_quarter z _ p,kinetic,← Finset.sum_div,← mul_div_assoc]

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
