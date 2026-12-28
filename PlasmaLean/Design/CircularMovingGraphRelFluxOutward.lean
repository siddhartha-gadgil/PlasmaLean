/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFluxCrossing

/-! # An exact boundary measurement on every bounded measurable volume -/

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

/-- Signed net energy exported through the boundary during the interval.
The argument of the derivative is computed solely on the crossing strips. -/
def outward (D : Set Space) (b u t : ℝ) :=
  deriv (fun h => ∫ n, m.crossing D b u t h n ∂isotropic) 0

variable {D : Set Space}

theorem crossing_deriv (md : MeasurableSet D) (bd : Bornology.IsBounded D) (b u t : ℝ) :
    HasDerivAt (fun h => ∫ n, m.crossing D b u t h n ∂isotropic)
      (∫ z in D, m.exportDensity b u t z) 0 := by
  have e := (m.total_deriv bd b u t).sub_const (∫ y, m.shifted b u t 0 y ∂law D)
  simpa only [funext (fun h => (m.crossing_integral md bd b u t h).2)] using e

theorem outward_eq (md : MeasurableSet D) (bd : Bornology.IsBounded D) (b u t : ℝ) :
    m.outward D b u t = ∫ z in D, m.exportDensity b u t z := (m.crossing_deriv md bd b u t).deriv

theorem outward_limit (md : MeasurableSet D) (bd : Bornology.IsBounded D) (b u t : ℝ) :
    Tendsto (fun h => (∫ n, m.crossing D b u t h n ∂isotropic)/h) (𝓝[≠] 0)
      (𝓝 (m.outward D b u t)) := by
  have e := hasDerivAt_iff_tendsto_slope_zero.mp (m.total_deriv bd b u t)
  simp only [zero_add,smul_eq_mul] at e
  rw [outward_eq m md bd]
  apply e.congr'
  filter_upwards with h
  rw [(m.crossing_integral md bd b u t h).2,div_eq_mul_inv,mul_comm]

theorem flux_integrable (bd : Bornology.IsBounded D) (b u t : ℝ) :
    IntegrableOn (m.exportDensity b u t) D := by
  have e := (Aperture.integrable bd (m.continuous_quotient_at b u t 0)).integral_prod_left
  change Integrable (fun z => ∫ n, m.drift b u t z (velocity n) ∂isotropic) (volume.restrict D)
  simpa only [quotient_zero] using e

theorem mean_integrable (bd : Bornology.IsBounded D) (b t : ℝ) :
    IntegrableOn (m.mean b t) D := by
  have e : Continuous (fun y : Domain => m.intensity b t y.1 (velocity y.2)) :=
    m.continuous_intensity b continuous_fst (velocity_cont.comp continuous_snd) continuous_const
  exact (Aperture.integrable bd e).integral_prod_left

end Medium

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
