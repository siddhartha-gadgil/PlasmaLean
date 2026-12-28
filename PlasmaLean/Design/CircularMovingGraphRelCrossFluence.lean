/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCrossAngles

/-! # Angular flux bounds for any intermediate initial occupation -/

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


open Bath Aperture

namespace Regime

variable {m : Medium} {S : ℝ → ℝ} {R L C t b : ℝ} {D : Set Space} (r : Regime m S R L)
include r

theorem intermediate (hb : b ∈ Icc 0 (S 0)) (ht : t ∈ Icc (0:ℝ) 10) (z v : Space) :
    m.intensity b t z v ∈ Icc 0 (L+R) := by
  have e := m.missing b t z v
  have g := m.missing (S 0) t z v
  have p : 0 < m.transmission t z v := Real.exp_pos _
  have a := (le_abs_self _).trans (show |m.intensity (S 0) t z v| ≤ L+R from
    r.intensity_upper ht z v)
  exact ⟨by linarith only [r.empty_nonneg ht z v,e,mul_nonneg hb.1 p.le],
    by linarith only [e,g,a,mul_le_mul_of_nonneg_right hb.2 p.le]⟩

theorem rayFluence_range (hb : b ∈ Icc 0 (S 0)) (ht : t ∈ Icc (0:ℝ) 10)
    (n : Direction) (z : Space) : m.rayFluence b t n z ∈ Icc 0 ((L+R)*t) := by
  have c : Continuous (fun s => m.intensity b s z (velocity n)) :=
    m.continuous_intensity _ continuous_const continuous_const continuous_id
  have a (u) (h : u ∈ Icc 0 t) := r.intermediate hb ⟨h.1,h.2.trans ht.2⟩ z (velocity n)
  refine ⟨intervalIntegral.integral_nonneg ht.1 (fun _ h => (a _ h).1),?_⟩
  have k := intervalIntegral.integral_mono_on (μ:=volume) ht.1 (c.intervalIntegrable _ _)
    (intervalIntegrable_const (c:=L+R)) (fun u hu => (a u hu).2)
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_comm t] at k
  exact k

end Regime

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
