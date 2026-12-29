/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticError

/-! # Physical dual-signal bound with both detector errors -/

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

variable {τ b c a ρ H h δ e Bmax η minD Z F t : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {α : Fin 6 → ℝ} {draw : ℝ≥0}
    {w : Sample d x y a α draw} {D : Set Space}

/-- Each protected observation in this physical pulse gives a prediction
using the combined helium spectrum and the instantaneous neutron source.
Momentum resolution may vary with position, and calibration of the two
integrated readings need not be identical. -/
theorem measured (s : Whole w ρ H h δ e Bmax η minD Z F)
    (ht : t ∈ Icc (a^2*2) (a^2*10))
    (m : MeasurableSet D) (sub : D ⊆ shielded d w.Λ (a^2)) (pos : 0 < volume.real D)
    {q : Space → Space → ℝ} (v : ∀ z, Response (q z)) {e₁ e₂ X Y : ℝ}
    (h₁ : Relative e₁
      (∫ z in D, detected (q z) (ReactionLaw.distribution (a^2) w.run.cells t z)) X)
    (h₂ : Relative e₂
      (∫ z in D, production (a^2) d.a.p w.P (ReactionLaw.distribution (a^2) w.run.cells t z)) Y) :
    0 < Y ∧ X / Y ∈ Ioo ((1-e₁)/(1+e₂) * (a^2*0.3325)) ((1+e₁)/(1-e₂) * (a^2*0.3382)) := by
  have p := pow_pos s.exterior.protected_pulse.scale 2
  have u : t ∈ Icc 0 (a^2*10) :=
    ⟨(mul_pos p (by norm_num : (0:ℝ) < 2)).le.trans ht.1,ht.2⟩
  exact (detected_band w.run p w.hc w.hq u m sub pos v).numeric_error p ht.1 h₁ h₂

/-- A direct instance with no geometric side conditions beyond the
sample itself. Both thresholds count the same fast helium inventory. -/
theorem core_pair (s : Whole w ρ H h δ e Bmax η minD Z F)
    (ht : t ∈ Icc 0 (a^2*10)) {E : Space → Space → ℝ} (me : ∀ z, Measurable (E z))
    (u : ∀ z x, |E z x - shellK Collision.A x| ≤ 200) :
    let f := ReactionLaw.distribution (a^2) w.run.cells t
    let U := d.diluteCore a w.Λ
    let read := fun l => ∫ z in U, detected (threshold l (E z)) (f z)
    0 < volume.real U ∧ read 350 = read 1500 ∧ read 1500 = (∫ z in U, helium (f z)) ∧
    Band (a^2) t (read 350) (∫ z in U, production (a^2) d.a.p w.P (f z)) := by
  intro f U read
  have p := s.exterior.protected_pulse
  obtain ⟨eq,count⟩ := threshold_pair w.run (pow_pos p.scale 2) ht
    p.region.1.measurableSet (core_subset d _ _) me u
  have j := core_window s ht
  refine ⟨j.1,eq,count,?_⟩
  have k : read 350 = ∫ z in U, helium (f z) := eq.trans count
  rw [k]
  exact j.2.2

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
