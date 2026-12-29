/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteMeasure
public import PlasmaLean.Design.CircularMovingGraphRelSpatialMeter

/-! # Pair scores and density thresholds in diluted physical coordinates -/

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

/-- Phase per unit physical volume in units of 10²⁰ particles per m³.
Momentum, the two-body kernel and the energy tests are unchanged. -/
abbrev Phase := Species.Momentum → ℝ

def population (k : ℝ) (u : Cell) : Phase := fun z => k⁻¹ * u z

def score (P : Parameters) (W : Space × Space → ℝ) (f : Phase) :=
  Kernel.Local.count volume volume (scaledRate P.c P.q * W)
    (fun p => f (0,p)) (fun p => f (1,p))

def number (f : Phase) (i : Fin 6) := ∫ p, f (i,p)

def mean (f : Phase) :=
  (∫ p, f (2,p) * shellK (restEnergy Bosch.electron) p) / number f 2

/-- Only the two number thresholds in this switch are calibrated to the
launch density. The two energy intervals stay fixed. -/
def gate (k : ℝ) (b : Calibrated) (f : Phase) :=
  let n := number f
  smoothTransition ((4-k*(n 0+n 1+n 2+n 3+n 4))*(1.9)⁻¹) *
  smoothTransition ((k*n 2-0.6)*(0.15)⁻¹) *
  smoothTransition (mean f - (b.low.energy+1)) *
  smoothTransition ((b.high.energy-0.3-mean f)*(0.3)⁻¹)

theorem pair (W : Space × Space → ℝ) :
    score P W (population k u) = k⁻¹^2 * rawScore P W u := by
  rw [score,rawScore,Kernel.Local.count,Kernel.Local.count,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [pairDensity,population]
  ring

theorem count_eq (i : Fin 6) :
    number (population k u) i = k⁻¹ * rawCount u i := by
  rw [number,rawCount,← integral_const_mul]
  rfl

theorem mean_eq (p : 0 < k) :
    mean (population k u) = rawMean u := by
  simp only [mean,rawMean,count_eq,population,mul_assoc,integral_const_mul]
  exact mul_div_mul_left _ _ (inv_ne_zero p.ne')

theorem gate_eq (p : 0 < k) :
    gate k b (population k u) = rawGate b u := by
  simp only [gate,rawGate,mean_eq u p,count_eq,mul_add,mul_inv_cancel_left₀ p.ne']

end ReactionLaw

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
