/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelOnsetOperating

/-! # Actual absorbed gain with pulsed startup assistance -/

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


namespace Booster

open Grey PhotonCost

variable {h : PulseHistory 10} {g : Geometry} {cap : ℝ≥0} {a : ℝ → PulseRate 10}

/-- The input with a pulse agrees at time t with charging only
that part of the auxiliary energy already consumed by t. -/
theorem prefix_equal (a : ℝ → PulseRate 10) (h : PulseHistory 10)
    {t : ℝ} (ht : t ∈ Retain.I) (n : 0 ≤ (a 1).total t) :
    inputAt (revise h a) t = inputAt (addDebit h ((a 1).total t) n) t := by
  rw [input a h ht]
  change (h.startupAbsorbed:ℝ) + (h.volume 1).aux.total t + (a 1).total t =
    (h.startupAbsorbed:ℝ) + (a 1).total t + (h.volume 1).aux.total t
  ring

theorem performance (tr : FinitePulseTransport (spatialTarget g) h)
    (op : PulseOperatingLimits (spatialTarget g) h)
    (p : Admissible a cap) (j : Surcharge h ((a 1).total 10))
    (old : 16.3396 ≤ h.fusion.total 10 / inputAt h 10) :
    FinitePulsePerformance (spec g cap) (revise h a) ∧
      816.98/50.1 ≤ (revise h a).fusion.total 10 / inputAt (revise h a) 10 := by
  have ht : (10:ℝ) ∈ Retain.I := by norm_num [Retain.I]
  have eq := prefix_equal a h ht j.nonnegative
  have pg : 0 < inputAt (revise h a) 10 := eq.symm ▸ j.revised_pos ht
  have gain : 816.98/50.1 ≤ (revise h a).fusion.total 10 / inputAt (revise h a) 10 := by
    rw [eq]
    exact j.gain old
  refine ⟨⟨⟨transport tr,operate op p⟩,j.paid.le,?_,pg,?_⟩,gain⟩
  · change 0 ≤ (plus (h.volume 1).aux (a 1)).total 10
    rw [plus_total _ _ ht,j.zero_aux _ ht,zero_add]
    exact j.nonnegative
  exact (le_div_iff₀ pg).mp (le_trans (by norm_num : (16:ℝ) ≤ 816.98/50.1) gain)

end Booster

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
