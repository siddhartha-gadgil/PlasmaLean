/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticDragProfiles

/-! # Physical normalization of the continuous drag comparison -/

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

namespace Drag

variable {a : Preparation} {c N t : ℝ} (z : Zone a c N)

variable {k τ d u y : ℝ} {E F : Draw → ℝ → ℝ}

/-- Birth source sampled at physical age u. Units are particles
per cubic metre per physical second. -/
def source (k t u : ℝ) : ℝ :=
  10^20 * (k⁻¹^2 * (N * ∫ x, births z (t/k) x (u/k) ∂marks a c))

/-- Number per cubic metre. The integral in age uses nominal seconds, so
one factor of k cancels against the physical clock. -/
def signal (k t y : ℝ) (E : Draw → ℝ → ℝ) :=
  (10^20 * (k⁻¹ * N)) * ∫ x, count (t/k) y (E x) (births z (t/k) x) ∂marks a c

theorem source_eq {P : Parameters} (v : Inventory z) (p : 0 < k)
    (hc : P.c = c) (hq : P.q = 0.01) (h : t-u ∈ Icc 0 (k*10)) :
    source z k t u =
      production k a.p P (ReactionLaw.population k (v.cell ((t-u)/k))) := by
  have ht := clock_time p h
  have j : t/k-u/k ∈ Icc (0:ℝ) 10 := by rw [← sub_div]; exact ht
  rw [production,gate_eq _ _ p,ReactionLaw.pair,mul_left_comm (rawGate _ _) (k⁻¹^2),
    ← Operation.events,Operation.reference_events v hc hq ht,
    source,births_rate z j,← sub_div]

theorem signal_gap (p : 0 < k) (q : 0 < τ) (m : d ∈ Icc 300 700)
    (s : t/k ∈ Icc (1.10*τ) 10)
    (hi : Detector (μ:=marks a c) τ d (t/k) (birthK a) E)
    (lo : Detector (μ:=marks a c) τ d (t/k) (birthK a) F) :
    Gap (signal z k t 350 F) (signal z k t 1500 E) := by
  have dn : 0 < N := (by norm_num : (0:ℝ) < 0.9).trans_le z.density.1
  exact (mixture (birth_profiles z s.2) (marks_positive z) q m s.1
    (support_birthK z) hi lo).scale (by positivity : 0 < 10^20 * (k⁻¹*N))

end Drag

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
