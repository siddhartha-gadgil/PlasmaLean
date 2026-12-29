/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticVolumes

/-! # Diagnostic on a nonempty physical region of the measured pulse -/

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

theorem core_subset (d : Device τ b) (a Λ : ℝ) :
    d.diluteCore a Λ ⊆ shielded d Λ (a^2) := by
  intro z hz
  exact ⟨d.v.dom.nested hz.1,fun bad => hz.2 (cthickening_mono
    (mul_le_mul_of_nonneg_left (by norm_num : (13:ℝ) ≤ 23) light_pos.le) _ bad)⟩

theorem core_finite (d : Device τ b) {Λ : ℝ} (p : 0 < a) (j : 0 < Λ) :
    volume (d.diluteCore a Λ) ≠ ⊤ := by
  let g := fun z : Space => a^2 • ((SI.light*Λ) • z)
  have u := d.v.dom.ci.image (show Continuous g by unfold g; fun_prop)
  have s : d.diluteCore a Λ ⊆ g '' closure (core d.v.R d.v.z) := by
    intro z hz
    refine ⟨Dilation.back (SI.light*Λ) (Dilation.back (a^2) z),subset_closure hz.1,?_⟩
    unfold g Dilation.back
    rw [smul_inv_smul₀ (mul_pos light_pos j).ne',smul_inv_smul₀ (pow_pos p 2).ne']
  exact ((measure_mono s).trans_lt u.measure_lt_top).ne

/-- Without an extra volume hypothesis there is already a nonempty
observation region in the very pulse carrying the magnetic surfaces. -/
theorem core_window (q : Whole w ρ H h δ e Bmax η minD Z F)
    (ht : t ∈ Icc 0 (a^2*10)) :
    let f := ReactionLaw.distribution (a^2) w.run.cells t
    let U := d.diluteCore a w.Λ
    0 < volume.real U ∧
    (∀ᵐ z ∂volume.restrict U, Band (a^2) t (helium (f z)) (production (a^2) d.a.p w.P (f z))) ∧
    Band (a^2) t (∫ z in U, helium (f z)) (∫ z in U, production (a^2) d.a.p w.P (f z)) := by
  intro f U
  have h₀ := q.exterior.protected_pulse
  have m := h₀.region
  have pos : 0 < volume.real U :=
    ENNReal.toReal_pos m.2.ne' (core_finite d h₀.scale h₀.positive)
  exact ⟨pos,observe w.run (pow_pos h₀.scale 2) w.hc w.hq ht m.1.measurableSet
    (core_subset d _ _) pos⟩

/-- Ratio of integrated observables on any protected volume. The strict
numerical bounds and the burn-in time both scale with the physical clock. -/
theorem shielded_numeric (q : Whole w ρ H h δ e Bmax η minD Z F)
    (ht : t ∈ Icc (a^2*2) (a^2*10))
    (m : MeasurableSet D) (sub : D ⊆ shielded d w.Λ (a^2)) (pos : 0 < volume.real D) :
    let f := ReactionLaw.distribution (a^2) w.run.cells t
    (∫ z in D, helium (f z)) / (∫ z in D, production (a^2) d.a.p w.P (f z)) ∈
      Ioo (a^2*0.3325) (a^2*0.3382) := by
  have p := pow_pos q.exterior.protected_pulse.scale 2
  have s : t ∈ Icc 0 (a^2*10) :=
    ⟨(mul_pos p (by norm_num : (0:ℝ) < 2)).le.trans ht.1,ht.2⟩
  exact (observe w.run p w.hc w.hq s m sub pos).2.numeric p ht.1

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
