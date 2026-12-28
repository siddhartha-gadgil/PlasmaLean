/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFluxSegment

/-! # Directional derivative of accumulated intensity for continuous media -/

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

/-- The change in fluence under a spatial shift of h times the ray
velocity, divided by h. The formula extends continuously to h=0. -/
def difference (b u t : ℝ) (z v : Space) (h : ℝ) :=
  (∫ s in u..t, m.segment b z v h s) +
    (average (fun r => m.intensity b r z v) u h - average (fun r => m.intensity b r z v) t h)

theorem continuous_difference (b u t : ℝ) (z v : Space) :
    Continuous (m.difference b u t z v) := by
  have a (s : ℝ) : Continuous (fun h => average (fun r => m.intensity b r z v) s h) :=
    continuous_average (f:=fun (_ : ℝ) r => m.intensity b r z v)
      (m.continuous_intensity _ continuous_const continuous_const continuous_snd)
      continuous_const continuous_id
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (a₀:=u) (s:=fun _ => t) (μ:=volume) (m.segment_cont b z v) continuous_const).add
    ((a u).sub (a t))

/-- Energy transported in the indicated direction per unit of area
and solid-angle probability, in the same normalized units. -/
def fluence (b u t : ℝ) (z v : Space) := ∫ s in u..t, m.intensity b s z v

theorem change (b u t : ℝ) (z v : Space) (h : ℝ) :
    m.fluence b u t (z+h • v) v - m.fluence b u t z v = h * m.difference b u t z v h := by
  have ci : Continuous (fun r => m.intensity b r z v) :=
    m.continuous_intensity _ continuous_const continuous_const continuous_id
  have cs : Continuous (m.segment b z v h) :=
    (m.segment_cont b z v).comp (continuous_const.prodMk continuous_id)
  have x : Continuous (fun s => m.intensity b (s-h) z v) :=
    ci.comp (continuous_id.sub continuous_const)
  have y : Continuous (fun s => h * m.segment b z v h s) := continuous_const.mul cs
  unfold fluence difference
  simp_rw [m.displacement b z v h]
  rw [intervalIntegral.integral_add (x.intervalIntegrable _ _)
      (y.intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    mul_add,← translated _ ci]
  ring

/-- No spatial differentiability of absorption, emission or even
instantaneous intensity is needed. -/
theorem directional (b u t : ℝ) (z v : Space) :
    HasDerivAt (fun h : ℝ => m.fluence b u t (z+h • v) v)
      ((∫ s in u..t, m.exchange b s z v)+(m.intensity b u z v-m.intensity b t z v)) 0 := by
  have j := secant (f:=fun h : ℝ => m.fluence b u t (z+h • v) v)
    (m.continuous_difference b u t z v) (fun h => by simpa using m.change b u t z v h)
  simpa only [difference,segment_zero,average_zero] using j

end Medium

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
