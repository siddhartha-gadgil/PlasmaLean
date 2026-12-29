/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyAshBalance

/-! # Direct measured-pulse version of the thermal branch balance -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

end Gross.Tree

namespace Dilute

open Gross.Tree Gross.Splice Gross.Windows Gross.Join Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks
open Kinetic Kinetic.Joint Restart.Dilated

variable {τ b c a : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {α : Fin 6 → ℝ} {draw : ℝ≥0}

set_option synthInstance.maxSize 512

open Device Restart.Genealogy Restart.Genealogy.Descendants

namespace Sample.Lineage

variable {w : Sample d x y a α draw} (s : w.Lineage)

/-- Tensor tests of the thermal trajectory after entry in the same
filtration as the conditional fast process and its marked event. -/
theorem ash_transport (ha : 0 < a) {ξ : ℝ → ℝ} {φ ψ : Space → ℝ}
    (h : ContDiff ℝ ∞ ξ) (f : ContDiff ℝ ∞ φ) (g : ContDiff ℝ ∞ ψ) :
    ∃ N : Duration (a^2) → Descendants.Chain → ℝ,
      Martingale N (filtration (pow_pos ha 2)) s.law ∧
      ∀ᵐ z ∂s.law, Continuous (fun j => N j z) ∧
        ∀ j : Duration (a^2), N j z =
          thermalValue (a^2) (Restart.Dilated.observable ξ φ ψ)
            (Restart.Dilated.operator 3 (DiluteMaxwell.electric a w.run)
              (DiluteMaxwell.magnetic a w.run) (fun r => (α 3 / r^3)/a^2) ξ φ ψ) z j.val := by
  have u := s.children.thermal_motion s.begun (pow_pos ha 2) h f g
  unfold thermalOperator at u
  rw [w.run.certified.rate_eq 3] at u
  exact u

/-- The same physical count witnesses an evolution equation for every
thermal momentum observable, with intensity from the fast history. -/
theorem ash_injection (ha : 0 < a) {ψ : Space → ℝ} (h : ContDiff ℝ ∞ ψ) :
    ∃ N : Duration (a^2) → Descendants.Chain → ℝ,
      Martingale N (filtration (pow_pos ha 2)) s.law ∧
      ∀ᵐ z ∂s.law, ∀ j : Duration (a^2), N j z = measuredAsh (a^2) ψ z j.val -
        accumulatedAsh (a^2) (Restart.Dilated.operator 3 (DiluteMaxwell.electric a w.run)
          (DiluteMaxwell.magnetic a w.run) (fun r => (α 3 / r^3)/a^2) 1 1 ψ) z j.val -
        (∫ u, ψ u ∂d.a.p.ash.law) * Restart.Dilated.exposure (a^2)
          (Restart.Dilated.hazard (a^2) (conversion d.a.p w.run.cells)) (fast z) j.val := by
  have u := s.children.ash_balance s.begun w.plan.labels.cuts.reg_E (pow_pos ha 2) h
  unfold thermalOperator at u
  rw [w.run.certified.rate_eq 3] at u
  exact u

end Sample.Lineage

end Dilute

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
