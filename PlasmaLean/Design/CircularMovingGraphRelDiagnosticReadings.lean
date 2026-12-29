/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticZone
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteReactionReadings
public import PlasmaLean.Design.CircularMovingGraphRelOperationReference
public import PlasmaLean.Design.CircularMovingGraphRelEvent

/-! # Instantaneous helium and neutron readings from a six-species distribution -/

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

/-- Fast helium in particles per cubic metre, integrated over all momenta. -/
def helium (f : ReactionLaw.Phase) : ℝ := 10^20 * ReactionLaw.number f 4

/-- Gated D–T reactions per cubic metre per second, one neutron birth
per event. This rate does not count particles reaching a detector. -/
def production (k : ℝ) (b : Calibrated) (P : Parameters) (f : ReactionLaw.Phase) : ℝ :=
  10^20 * (ReactionLaw.gate k b f * ReactionLaw.score P 1 f)

variable {k t : ℝ} {b : Calibrated} {P : Parameters}

theorem helium_eq (u : ℝ → Space → Cell) (z : Space) :
    helium (distribution k u t z) = channel k k⁻¹ (Operation.fast u) t z := by
  rw [helium,ReactionLaw.distribution,count_eq,channel,smul_eq_mul,Operation.fast]
  ring

theorem production_eq (p : 0 < k) (u : ℝ → Space → Cell) (z : Space) :
    production k b P (distribution k u t z) =
      channel k (k⁻¹^2) (Operation.powers b P u).release t z / Fusion.fusionEnergy := by
  rw [← show (ReactionLaw.power k (Operation.powers b P u)).release t z =
    channel k (k⁻¹^2) (Operation.powers b P u).release t z from rfl,
    ← readings_eq b P p u]
  apply (eq_div_iff event_unit_pos.ne').mpr
  dsimp only [production,readings]
  ring

/-- Positive neutron production and a two-sided bound in seconds on the
ratio of the two observables. Both inequalities apply to every time,
including the instant of launch when the fast population vanishes. -/
structure Band (k t F r : ℝ) : Prop where
  pos : 0 < r
  bounds : F / r ∈ Icc (k * Rel.Diagnostic.span 3 (t/k))
    (k * Rel.Diagnostic.span 2.957 (t/k))

theorem Band.numeric {F r : ℝ} (h : Band k t F r) (p : 0 < k) (m : k*2 ≤ t) :
    F / r ∈ Ioo (k*0.3325) (k*0.3382) := by
  have e : k * ((F/r)/k) = F/r := mul_div_cancel₀ _ p.ne'
  have q := Rel.Diagnostic.numeric ((le_div_iff₀ p).mpr ((mul_comm 2 k).le.trans m))
    (x:=(F/r)/k) ⟨(mul_le_mul_iff_right₀ p).mp (e.symm ▸ h.bounds.1),
      (mul_le_mul_iff_right₀ p).mp (e.symm ▸ h.bounds.2)⟩
  rw [← e]
  exact ⟨mul_lt_mul_of_pos_left q.1 p,mul_lt_mul_of_pos_left q.2 p⟩

theorem Band.scale {F r m : ℝ} (h : Band k t F r) (p : 0 < m) :
    Band k t (m * F) (m * r) := by
  refine ⟨mul_pos p h.pos,?_⟩
  rw [mul_div_mul_left _ _ p.ne']
  exact h.bounds

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
