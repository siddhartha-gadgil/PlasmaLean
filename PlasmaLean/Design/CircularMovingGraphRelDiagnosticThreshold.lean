/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticInventory

/-! # Resolving two helium populations without a species label -/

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

namespace Diagnostic

open ReactionLaw PlasmaLean.Contract

/-- A measurable detector on the combined helium spectrum. Between
the two occupied bands the response need not be sharp, or radial. -/
structure Response (q : Space → ℝ) : Prop where
  measurable : Measurable q
  range : ∀ p, q p ∈ Icc 0 1
  low : ∀ p, shellK Collision.A p ∈ Icc 0 100 → q p = 0
  high : ∀ p, shellK Collision.A p ∈ Ioo 1700 6100 → q p = 1

/-- Total number detected per cubic metre from the sum of the
thermal and fast helium spectra, with a common response function. -/
def detected (q : Space → ℝ) (f : ReactionLaw.Phase) :=
  10^20 * ∫ p, (f (3,p) + f (4,p)) * q p

/-- Count if the reconstructed kinetic energy strictly exceeds h keV. -/
def threshold (h : ℝ) (E : Space → ℝ) (p : Space) : ℝ := if h < E p then 1 else 0

/-- A bounded reconstruction error allows a whole interval of thresholds.
The true lower edge for fast helium is open and the ash edge is closed. -/
theorem threshold_response {E : Space → ℝ} {δ h : ℝ} (m : Measurable E)
    (e : ∀ p, |E p - shellK Collision.A p| ≤ δ)
    (lo : 100 + δ ≤ h) (hi : h ≤ 1700 - δ) : Response (threshold h E) := by
  refine ⟨Measurable.ite (measurableSet_lt measurable_const m) measurable_const measurable_const,
    fun p => ?_,fun p a => ?_,fun p a => ?_⟩
  · unfold threshold
    split <;> simp
  · exact ite_eq_right (not_lt.mpr (by linarith only [(abs_le.mp (e p)).2,a.2,lo]))
  exact ite_eq_left (by linarith only [(abs_le.mp (e p)).1,a.1,hi])

theorem threshold_900 {E : Space → ℝ} (m : Measurable E)
    (e : ∀ p, |E p - shellK Collision.A p| ≤ 800) : Response (threshold 900 E) :=
  threshold_response m e (by norm_num) (by norm_num)

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
