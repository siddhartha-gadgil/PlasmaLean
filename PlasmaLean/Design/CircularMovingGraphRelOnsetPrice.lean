/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelOnsetEnergy

/-! # One small launch energy bound for all selected runs -/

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


variable {F : Space → ℝ} {χ M t : ℝ} (c : Rel.Control)
    (p : 0 < χ) (cf : Continuous F) (lo : ∀ z, 4 ≤ F z) (hi : ∀ z, F z ≤ M)
include lo hi

theorem boost_rate (ht : t ∈ Icc (0:ℝ) 10) (z : Space) :
    (medium c p cf).boost (source c χ 0) t z ∈
      Icc 0 (32*M*Real.exp (-(1/(2*χ)*t))) := by
  have e := (regime c p cf lo).boost_bounds ht (fun _ h => lower c p cf lo h)
    (upper c p cf lo hi ht) z
  rwa [show M/χ*(32*χ) = 32*M by field_simp] at e

theorem boost_cost (ht : t ∈ Icc (0:ℝ) 10) (z : Space) :
    (medium c p cf).energyBoost (source c χ 0) t z ∈ Icc 0 (64*M*χ) := by
  let m := medium c p cf
  let q := source c χ 0
  have pm : 0 < M := lt_of_lt_of_le (by norm_num) ((lo z).trans (hi z))
  have k := m.boost_time q z
  have e : Continuous (fun s => 32*M*Real.exp (-(1/(2*χ)*s))) := by fun_prop
  constructor
  · exact intervalIntegral.integral_nonneg ht.1 fun u hu =>
      (boost_rate c p cf lo hi ⟨hu.1,hu.2.trans ht.2⟩ z).1
  have a := intervalIntegral.integral_mono_on (μ:=volume) ht.1
    (k.intervalIntegrable _ _) (e.intervalIntegrable _ _) (fun u hu =>
      (boost_rate c p cf lo hi ⟨hu.1,hu.2.trans ht.2⟩ z).2)
  exact a.trans ((exponential_cost (by positivity) (by positivity)).trans_eq (by field_simp; ring))

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
