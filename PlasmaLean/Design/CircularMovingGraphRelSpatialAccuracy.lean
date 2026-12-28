/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialOperating

/-! # Quantitative estimates on any recorded history of a physical test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract


variable {A O W B : Set Space} {lo hi C Λ : ℝ}

/-- Retain the measured errors, so the strict reserve and gain can be
read off on exactly the history furnished by the operating theorem. -/
def PulsePlan.Accurate (p : PulsePlan x y A O W B lo hi C Λ) (ha : a.Sharp) : Prop :=
  ∀ {ε : ℝ} {u : SI.Input (Dilation.back (SI.light*Λ) ⁻¹' W)}
    {d : ℝ → ℝ → ℝ} {h : PulseHistory 10},
    u.Valid x y (Dilation.back (SI.light*Λ) ⁻¹' A)
      (Dilation.back (SI.light*Λ) ⁻¹' O) (SI.light*13) C ε →
    Passed p.labels.cuts u.state.signals u.thermal.meter p.grid (SI.light*Λ) d h →
    Retain.SpatialErrors p.labels.cuts.geometry (x.reference ha) (y.reference ha)
      (occupied (Dilation.back (SI.light*Λ) ⁻¹' O) p.E) h

theorem accurate_plans (ha : a.Sharp)
    (ri : Regular A) (ro : Regular O) (rb : Regular B) (ba : closure B ⊆ A) (ao : A ⊆ O)
    (pa : 0 < volume.real A) (ma : volume.real A < volume.real O) (op : IsOpen W)
    (pc : 0 < lo) (hi C : ℝ) :
    ∀ᶠ Λ in atTop, ∀ p : PulsePlan x y A O W B lo hi C Λ, p.Accurate ha := by
  have pr : 0 ≤ SI.light*13 := mul_nonneg Spatial.light_pos.le (by norm_num)
  obtain ⟨D,_,tube⟩ := common_tube ri ro rb ba ao
    (show 0 < SI.light*13 + 2 by linarith)
  let M := max 20 (max D (SI.System.envelope C))
  have pm : 20 ≤ M := le_max_left _ _
  have md : D ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have mc : SI.System.envelope C ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have pe : 0 < 0.0003*Fusion.keV := by norm_num [Fusion.keV]
  have g : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop Spatial.light_pos
  filter_upwards [g.eventually tube, g.eventually (eventual_profiles (W:=W) (B:=B)
    (C:=hi) ri ro pa ma pc pm),g.eventually (eventual_small_layer (W:=W) (B:=B)
    (c:=lo) (C:=hi) ri ro pa (M:=M) (by linarith only [pm]) pe)] with Λ cov pro small p
  obtain ⟨bad,t⟩ := cov
  have size := t.size.trans (mul_le_mul_of_nonneg_right md (sq_nonneg _))
  have lr : SI.light*13 ≤ SI.light*13+2 := by linarith
  have c : Continuous (Dilation.back (SI.light*Λ)) := by unfold Dilation.back; fun_prop
  have sub := subset_closure.trans p.labels.wall
  intro ε u d h valid pass
  have data := SI.System.spatial valid.locality valid.uniform valid.reactions ha
    p.labels.cuts.reg_A.op.measurableSet p.labels.cuts.reg_O.op.measurableSet
    (op.preimage c).measurableSet sub p.labels.cuts.reg_E.bd.measure_lt_top.ne
    ⟨t.measurable,(cthickening_mono lr _).trans t.inner,(cthickening_mono lr _).trans t.outer⟩ mc
  obtain ⟨_,laws⟩ := data.laws
  obtain ⟨D',V,N,inc,th,read⟩ := data.readings
  have co := p.mesh.controlled t pr le_rfl th.pv th.pn th.dispersion th.moments th.count_bound th.quiet
  exact inventory_errors p.labels.cuts (small _ _ p.labels bad t.finite size t.separated.symm)
    t.measurable (pro _ _ p.labels t.finite size data.profiles pass.profile)
    (read.measured p.labels.cuts sub laws t.measurable co inc pass.recorded)

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
