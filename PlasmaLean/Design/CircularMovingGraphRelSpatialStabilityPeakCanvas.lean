/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakResolved
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakColumn
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupTrace

/-! # From spatially recentered space-time limits to a compact comparison profile -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Timelike

open Tail

variable {m q : Fin 6 → ℝ} {b : Symbol} {c : Profile}
    {pm : ∀ i, 0 < m i} {D H : Flight.Field} {T t s A C L S X U J : ℝ}
    {K : Space → ℝ} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {u : History T}
    {F : Space × ℝ → ℝ} {f : ℝ → Total} {g : Total} {y : Space}
    {rate : Fin 6 → ℝ → ℝ}

open Discrepancy
variable {τ β : ℝ} {Y : Fin 6 → Spacetime → Space → ℝ}
    {V : Spacetime → Frame} {Z : Spacetime → ℝ} {x : Space}

def canvas (τ : ℝ) := closedBall (0:Space) (2*τ+5)
abbrev screen (τ : ℝ) := sectionSet τ (canvas τ)
abbrev region₀ (τ : ℝ) := Discrepancy.Rays.region τ (canvas τ)

theorem canvas_compact (τ : ℝ) : IsCompact (canvas τ) := isCompact_closedBall _ _
theorem screen_meas (τ : ℝ) : MeasurableSet (screen τ) := section_meas τ measurableSet_closedBall

instance (τ : ℝ) : IsFiniteMeasure (region₀ τ) := by
  refine isFiniteMeasure_restrict.mpr ?_
  have sub : screen τ ⊆ Discrepancy.window τ 0 (2*τ+6) := by
    intro z h
    exact ⟨h.1,closedBall_subset_ball (by linarith : 2*τ+5 < 2*τ+6) h.2⟩
  obtain ⟨K,k,j⟩ := window_compact τ 0 (2*τ+6)
  exact ((measure_mono (sub.trans j)).trans_lt k.measure_lt_top).ne

theorem screen_ae {P : Spacetime → Prop} (h : ∀ᵐ z ∂region₀ τ, P z) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 τ), ∀ᵐ z : Space, z ∈ ball (0:Space) (2*τ+5) →
      P (WithLp.toLp 2 (t,z)) := by
  have d := (WithLp.volume_preserving_toLp ℝ Space).quasiMeasurePreserving.ae
    ((ae_restrict_iff' (screen_meas τ)).mp h)
  rw [Measure.volume_eq_prod] at d
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  filter_upwards [ae_restrict_of_ae (Measure.ae_ae_of_ae_prod d),
    ae_restrict_mem measurableSet_Ioo] with t ht k
  filter_upwards [ht] with z hz b
  exact hz ⟨k,ball_subset_closedBall b⟩

theorem build_profile (i : Integrable V (region₀ τ)) :
    ∃ W : Atlas, Integrable W ∧ StronglyMeasurable W ∧
      ∀ᵐ t ∂volume.restrict (Ioc 0 τ), ∀ᵐ z : Space, z ∈ ball (0:Space) (2*τ+5) →
        W (t,z) = V (WithLp.toLp 2 (t,z)) := by
  let F := (screen τ).indicator V
  have j : Integrable F := (integrable_indicator_iff (screen_meas τ)).mpr i
  obtain ⟨m,k,hm⟩ := j.aestronglyMeasurable
  have p := WithLp.volume_preserving_toLp ℝ Space
  refine ⟨m ∘ WithLp.toLp 2,
    p.integrable_comp_of_integrable (j.congr hm),k.comp_measurable p.measurable,?_⟩
  apply screen_ae (P:=fun z => m z = V z)
  filter_upwards [ae_restrict_of_ae hm,ae_restrict_mem (screen_meas τ)] with z e h
  exact e.symm.trans (indicator_of_mem h V)

theorem build_error (i : Integrable Z (region₀ τ)) :
    ∃ W : ℝ × Space → ℝ, Integrable W ∧ Measurable W ∧ (∀ z, 0 ≤ W z) ∧
      (∫ z, W z) = (∫ z, |Z z| ∂region₀ τ) ∧
      ∀ᵐ t ∂volume.restrict (Ioc 0 τ), ∀ᵐ z : Space, z ∈ ball (0:Space) (2*τ+5) →
        W (t,z) = |Z (WithLp.toLp 2 (t,z))| := by
  let F := (screen τ).indicator Z
  have j : Integrable F := (integrable_indicator_iff (screen_meas τ)).mpr i
  obtain ⟨m,k,hm⟩ := j.aestronglyMeasurable
  have p := WithLp.volume_preserving_toLp ℝ Space
  refine ⟨fun z => |m (WithLp.toLp 2 z)|,
    (p.integrable_comp_of_integrable (j.congr hm)).abs,
    (k.measurable.comp p.measurable).norm,fun _ => abs_nonneg _,?_,?_⟩
  · rw [p.integral_comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).symm.toHomeomorph.measurableEmbedding
      (fun z => |m z|)]
    rw [← integral_indicator (screen_meas τ)]
    apply integral_congr_ae
    filter_upwards [hm] with z hz
    by_cases b : z ∈ screen τ <;> simp [← hz,F,indicator,b]
  apply screen_ae (P:=fun z => |m z| = |Z z|)
  filter_upwards [ae_restrict_of_ae hm,ae_restrict_mem (screen_meas τ)] with z e h
  exact congrArg abs (e.symm.trans (indicator_of_mem h Z))

end Timelike
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
