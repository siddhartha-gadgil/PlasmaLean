/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFluxAperture

/-! # First variation of transported fluence across an arbitrary bounded region -/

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


namespace Grey


open Bath

namespace Medium

variable (m : Medium)

open Aperture

/-- Fluence sampled a time h along each directed ray. -/
def shifted (b u t h : ℝ) (y : Domain) :=
  m.fluence b u t (y.1 + h • velocity y.2) (velocity y.2)

def quotient (b u t h : ℝ) (y : Domain) :=
  m.difference b u t y.1 (velocity y.2) h

theorem continuous_shifted (b u t h : ℝ) : Continuous (m.shifted b u t h) :=
  m.continuous_fluence (z:=fun y : Domain => y.1+h • velocity y.2)
    (v:=fun y => velocity y.2) b u t (by unfold velocity; fun_prop) (velocity_cont.comp continuous_snd)

theorem continuous_quotient (b u t : ℝ) : Continuous (Function.uncurry (m.quotient b u t)) :=
  m.difference_pair b u t (continuous_fst.comp continuous_snd)
    (velocity_cont.comp (continuous_snd.comp continuous_snd)) continuous_fst

theorem quotient_zero (b u t : ℝ) (y : Domain) :
    m.quotient b u t 0 y = m.drift b u t y.1 (velocity y.2) := by
  simp only [quotient,difference,segment_zero,average_zero,drift_eq]

theorem continuous_quotient_at (b u t h : ℝ) : Continuous (m.quotient b u t h) :=
  m.difference_pair b u t continuous_fst (velocity_cont.comp continuous_snd) continuous_const

variable {D : Set Space}

theorem total_change (bd : Bornology.IsBounded D) (b u t h : ℝ) :
    (∫ y, m.shifted b u t h y ∂law D) - (∫ y, m.shifted b u t 0 y ∂law D) =
      h * (∫ y, m.quotient b u t h y ∂law D) := by
  rw [← integral_sub (Aperture.integrable bd (m.continuous_shifted b u t h))
    (Aperture.integrable bd (m.continuous_shifted b u t 0)),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simpa only [shifted,quotient,zero_smul,add_zero] using m.change b u t y.1 (velocity y.2) h

theorem total_deriv (bd : Bornology.IsBounded D) (b u t : ℝ) :
    HasDerivAt (fun h => ∫ y, m.shifted b u t h y ∂law D)
      (∫ z in D, m.exportDensity b u t z) 0 := by
  have e := secant (f:=fun h => ∫ y, m.shifted b u t h y ∂law D)
    (total bd (m.continuous_quotient b u t)) (m.total_change bd b u t)
  rw [pair bd (m.continuous_quotient_at b u t 0)] at e
  simpa only [quotient_zero,exportDensity] using e

end Medium

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
