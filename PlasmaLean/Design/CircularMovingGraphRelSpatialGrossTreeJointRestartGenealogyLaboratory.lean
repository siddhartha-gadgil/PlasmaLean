/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyCompensation

/-! # The charged branch and marked compensator for every physical sample -/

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

theorem simultaneous (ha : 0 < a) :
    Descendants.Shared (pow_pos ha 2) (DiluteMaxwell.electric a w.run)
      (DiluteMaxwell.magnetic a w.run) (fun v => (α 4 / v^3)/a^2)
      (conversion d.a.p w.run.cells) s.law :=
  s.children.shared s.begun w.plan.labels.cuts.reg_E (pow_pos ha 2)

theorem marked (ha : 0 < a) {φ : Space → ℝ}
    (m : Measurable φ) (h : Integrable φ d.a.p.ash.law) :
    ∃ N : Duration (a^2) → Descendants.Chain → ℝ,
      Martingale N (filtration (pow_pos ha 2)) s.law ∧
      ∀ᵐ z ∂s.law, ∀ j : Duration (a^2), N j z = reward φ j z -
        (∫ x, φ x ∂d.a.p.ash.law) *
          Restart.Dilated.exposure (a^2)
            (Restart.Dilated.hazard (a^2) (conversion d.a.p w.run.cells)) (fast z) j.val :=
  s.children.compensation s.begun w.plan.labels.cuts.reg_E (pow_pos ha 2) m h

/-- A concrete marked count. On the converted branch the reward
is the actual entry kinetic energy in keV. -/
theorem thermal_energy (ha : 0 < a) :
    ∃ N : Duration (a^2) → Descendants.Chain → ℝ,
      Martingale N (filtration (pow_pos ha 2)) s.law ∧
      ∀ᵐ z ∂s.law, ∀ j : Duration (a^2), N j z = reward (shellK Collision.A) j z -
        22.5 * Restart.Dilated.exposure (a^2)
          (Restart.Dilated.hazard (a^2) (conversion d.a.p w.run.cells)) (fast z) j.val := by
  have v := s.marked ha (φ:=shellK Collision.A) (kinetic_meas _) (ash_integrable _).1
  rw [ash_mean] at v
  exact v

end Sample.Lineage

end Dilute

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
