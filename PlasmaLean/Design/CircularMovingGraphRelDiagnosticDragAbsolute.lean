/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticDragSlices

/-! # Absolute comparison with the physical neutron-birth reading -/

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

variable {τ b c a ρ H h δ e Bmax η minD Z F t : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {α : Fin 6 → ℝ} {draw : ℝ≥0}
    {w : Sample d x y a α draw} {D : Set Space}


variable {σ j l g : ℝ}

/-- Absolute count lower bound for exact reconstruction of an
intermediate band. The source is instantaneous production at observation
time, and the prefactor uses the physical duration. -/
theorem absolute_lower (s : Whole w ρ H h δ e Bmax η minD Z F)
    (m : MeasurableSet D) (sub : D ⊆ shielded d w.Λ (a^2)) (pos : 0 < volume.real D)
    (p : 0 < σ) (q : 0 < j) (r : 0 < l) (v : l < g) (z : g ≤ 1700)
    (u : t/a^2 ∈ Icc (σ * cross j 6100 l) 10) :
    (a^2 * (σ * cross j g l)) *
      (∫ b in D, production (a^2) d.a.p w.P (ReactionLaw.distribution (a^2) w.run.cells t b)) ≤
      (∫ b in D, exactField d x y w.Λ (a^2) t σ j l b) -
        (∫ b in D, exactField d x y w.Λ (a^2) t σ j g b) := by
  have pk := pow_pos s.exterior.protected_pulse.scale 2
  have ht : t-0 ∈ Icc 0 (a^2*10) := by
    have tv := (mul_pos p (cross_pos q r (by linarith only [v,z]))).le.trans u.1
    rw [sub_zero]
    exact ⟨by simpa only [zero_mul] using (le_div_iff₀ pk).mp tv,((div_le_iff₀ pk).mp u.2).trans_eq (mul_comm _ _)⟩
  have e₀ := integral_congr_ae (source_marginal s m sub ht)
  rw [sub_zero] at e₀
  rw [← e₀]
  exact slices pk p q r v z u pos

theorem absolute_numeric (s : Whole w ρ H h δ e Bmax η minD Z F)
    (m : MeasurableSet D) (sub : D ⊆ shielded d w.Λ (a^2)) (pos : 0 < volume.real D)
    (p : 0 < σ) (u : t/a^2 ∈ Icc (1.105*σ) 10) :
    (a^2 * (σ * 0.454)) *
      (∫ b in D, production (a^2) d.a.p w.P (ReactionLaw.distribution (a^2) w.run.cells t b)) <
      (∫ b in D, exactField d x y w.Λ (a^2) t σ 500 350 b) -
        (∫ b in D, exactField d x y w.Λ (a^2) t σ 500 1500 b) := by
  have pk := pow_pos s.exterior.protected_pulse.scale 2
  have ht : t ∈ Icc 0 (a^2*10) := by
    have tv := (mul_pos (by norm_num : (0:ℝ) < 1.105) p).le.trans u.1
    exact ⟨by simpa only [zero_mul] using (le_div_iff₀ pk).mp tv,((div_le_iff₀ pk).mp u.2).trans_eq (mul_comm _ _)⟩
  apply lt_of_lt_of_le _ (absolute_lower (j:=500) (l:=350) (g:=1500) s m sub pos p
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨(mul_le_mul_of_nonneg_left middle_critical.2.le p.le).trans
      ((mul_comm _ _).trans_le u.1),u.2⟩)
  exact mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left middle_critical.1 p) pk)
    (observe w.run pk w.hc w.hq ht m sub pos).2.pos

end Drag

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
