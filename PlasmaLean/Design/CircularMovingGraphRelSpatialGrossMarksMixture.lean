/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossMarksTagged

/-! # Tagged mixture for total laboratory kinetic energy -/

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

namespace Gross.Marks
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action
open Cuts.PhaseMoment


theorem mixture {ρ : Fin 4 → ℝ → Space → ℝ} {J : Fin 4 → ℝ → Space → Space}
    {L : Fin 4 → Cloud} (k : ∀ i, Law (ρ i) (J i) (L i)) :
    Law (∑ i, ρ i) (∑ i, J i) (fun z => ∑ i, L i z) := by
  constructor
  · intro A a
    simp only [sum_apply]
    exact Finset.measurable_sum _ fun i _ => (k i).joint _ a
  · intro z
    let (i : Fin 4) : IsFiniteMeasure (L i z) := (k i).finite z
    infer_instance
  · intro z
    let (i : Fin 4) : IsFiniteMeasure (L i z) := (k i).finite z
    rw [measureReal_def,sum_apply,ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => (k i).mass z
  · intro z
    rw [integral_finsetSum_measure (fun i _ => (k i).integrable z)]
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => (k i).mean z
  intro z v
  rw [sum_apply]
  exact Finset.sum_eq_zero fun i _ => (k i).diffuse z v

variable {W : Set Space} (y : SI.System W)

/-- Number-weighted momentum observation for a specified species. -/
def particles (i : Fin 4) :=
  tagged i (y.u i).R (part (y.u i).f (fun _ => 1))

/-- Kinetic-energy weighting refers to the same momentum distribution. -/
def thermal (i : Fin 4) :=
  tagged i (y.u i).R (part (y.u i).f (SI.kinetic i))

def laboratory : Cloud := fun z => ∑ i, thermal y i z

theorem weighted_law (i : Fin 4) {w : Space → ℝ} (d : ContDiff ℝ ∞ w)
    (n : ∀ p, 0 ≤ w p) :
    Law ((y.u i).moment w)
      (PhaseMoment.mean (y.u i).R (Cuts.transport (y.u i).f (y.u i).V w))
      (tagged i (y.u i).R (part (y.u i).f w)) := by
  rw [y.velocity]
  exact tagged_law ((y.u i).parts d)
    (fun t x => ((y.u i).bd t x).mono fun p h => mul_nonneg (n _) h.1.1) i

theorem particles_law (i : Fin 4) : Law (y.u i).number (y.flux i) (particles y i) :=
  weighted_law y i (w:=fun _ => 1) contDiff_const (fun _ => zero_le_one)

theorem thermal_law (i : Fin 4) :
    Law ((y.u i).moment (SI.kinetic i)) (y.energyFlux i) (thermal y i) :=
  weighted_law y i (SI.smooth i) (kinetic_nonneg i)

theorem laboratory_law : Law y.lab y.rate (laboratory y) :=
  mixture (thermal_law y)

end Gross.Marks

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
