/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCapTransportMoving
public import TauCeti.MeasureTheory.Function.Lp.Translation

/-! # Global field regularity for bounded volume currents -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.RelBackground
open Fields MeasureTheory Set Filter Topology MaxwellGroup CoilControl
open Bath.Burn.Rel.Flight Bath.Burn.Rel.Flight.Species
open scoped ENNReal NNReal ContDiff
open Metric

def poleCut (R : ℝ) := (ball (0:Space) (4*R)).indicator
  (fun z : Space => (‖z‖^3)⁻¹ • (-z))

theorem poleCut_int (R : ℝ) : Integrable (poleCut R) := by
  apply (part_int R).mono'
  · unfold poleCut
    exact ((by fun_prop : Measurable (fun z : Space => (‖z‖^3)⁻¹ • (-z))).indicator
      measurableSet_ball).aestronglyMeasurable
  filter_upwards with z
  by_cases a : z ∈ ball (0:Space) (4*R)
  · rw [poleCut,part,indicator_of_mem a,indicator_of_mem a,norm_smul,norm_neg,
      Real.norm_of_nonneg (by positivity : 0 ≤ (‖z‖^3)⁻¹)]
    by_cases b : ‖z‖ = 0
    · simp [b]
    exact le_of_eq (by field_simp)
  simp [poleCut,part,a]

variable {J : Space → Space} {C K : Set Space} {ρ κ : ℝ} {N : ℕ} {m : Fin N → Mount}

theorem cut_identity {R : ℝ} (h : 0 < R) (supp : ∀ y, J y ≠ 0 → ‖y‖ ≤ R)
    (x : Space) (hx : ‖x‖ ≤ R) (y : Space) :
    currentKernel x y (J y) = crossBilinear (J y) (poleCut R (y-x)) := by
  by_cases b : J y = 0
  · rw [currentKernel,b,← crossBilinear_apply,map_zero]
    simp
  have a : y-x ∈ ball (0:Space) (4*R) := mem_ball_zero_iff.mpr
    (by linarith [norm_sub_le y x,supp y b])
  rw [poleCut,indicator_of_mem a,map_smul,neg_sub,norm_sub_rev,crossBilinear_apply]
  rfl

theorem raw_cont (b : BoundedWinding κ J) (cp : IsCompact C) (off : ∀ x ∉ C, J x = 0) :
    Continuous (raw J) := by
  obtain ⟨R,r⟩ := cp.exists_bound_of_continuousOn (continuous_id (X := Space)).continuousOn
  obtain ⟨A,_,a⟩ := b.bounded
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let B := max R (‖x‖+1)
  have h : ‖x‖ < B := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have eq := cut_identity ((norm_nonneg _).trans_lt h)
    (J:=J) (fun y hy => (r y (by_contra fun d => hy (off y d))).trans (le_max_left _ _))
  have t := ((poleCut_int B).tendsto_integral_norm_translate_sub
    (show Tendsto id (𝓝 x) (𝓝 x) from tendsto_id)).const_mul A
  rw [mul_zero] at t
  change Tendsto (raw J) (𝓝 x) (𝓝 (raw J x))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ t
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h)] with y hy
  simp only [id_eq]
  rw [raw,raw,← integral_sub (b.kernel y) (b.kernel x),← integral_const_mul]
  apply norm_integral_le_of_norm_le
    ((((poleCut_int B).comp_sub_right y).sub ((poleCut_int B).comp_sub_right x)).norm.const_mul A)
  filter_upwards with z
  rw [eq y (le_of_lt hy) z,eq x h.le z,← map_sub,crossBilinear_apply]
  exact (norm_cross_le _ _).trans (mul_le_mul_of_nonneg_right (a z).1 (norm_nonneg _))

theorem winding_cont (b : BoundedWinding κ J) (cp : IsCompact C) (off : ∀ x ∉ C, J x = 0) :
    Continuous (volumeField κ J) :=
  by
    change Continuous (fun x => (κ/(4*Real.pi)) • raw J x)
    exact (continuous_const (y:=κ/(4*Real.pi))).smul (raw_cont b cp off)

theorem winding_decay (b : BoundedWinding κ J) (cp : IsCompact C) (off : ∀ x ∉ C, J x = 0) :
    Tendsto (volumeField κ J) (cocompact Space) (𝓝 0) := by
  obtain ⟨R,r⟩ := cp.exists_bound_of_continuousOn (continuous_id (X := Space)).continuousOn
  have supp (x : Space) (hx : J x ≠ 0) : ‖x‖ ≤ max 1 R :=
    (r x (by_contra fun d => hx (off x d))).trans (le_max_right _ _)
  suffices t : Tendsto (raw J) (cocompact Space) (𝓝 0) by
    change Tendsto (fun x => (κ/(4*Real.pi)) • raw J x) _ _
    simpa only [smul_zero] using t.const_smul (κ/(4*Real.pi))
  have u : Tendsto (fun x : Space => 1+‖x‖^2) (cocompact Space) atTop :=
    tendsto_atTop_add_const_left _ _
      ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp tendsto_norm_cocompact_atTop)
  have v := ((tendsto_const_nhds (x:=(8:ℝ))).div_atTop u).mul_const (∫ y, ‖J y‖)
  rw [zero_mul] at v
  refine squeeze_zero_norm' ?_ v
  exact (tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop _)).mono
    fun x hx => raw_far (le_max_left 1 R) supp b.integrable x hx

theorem finite_cont (ok : ∀ i, LoopOK K (m i).line)
    (clear : ∀ i, (m i).Clear K ρ) (κ : ℝ) (amps : Fin N → ℝ) :
    Continuous (volumeField κ (totalCurrent m ρ amps)) := by
  obtain ⟨cp,_,off,_⟩ := finite_vacuum (μ := κ) ok clear amps
  exact winding_cont (bounded_winding m clear κ amps) cp off

theorem finite_decay (ok : ∀ i, LoopOK K (m i).line)
    (clear : ∀ i, (m i).Clear K ρ) (κ : ℝ) (amps : Fin N → ℝ) :
    Tendsto (volumeField κ (totalCurrent m ρ amps)) (cocompact Space) (𝓝 0) := by
  obtain ⟨cp,_,off,_⟩ := finite_vacuum (μ := κ) ok clear amps
  exact winding_decay (bounded_winding m clear κ amps) cp off

theorem finite_scaled_meas (ok : ∀ i, LoopOK K (m i).line)
    (clear : ∀ i, (m i).Clear K ρ) (κ : ℝ) (amps : Fin N → ℝ) (L : ℝ) :
    Measurable (volumeField κ (totalCurrent m ρ amps) ∘ GraphMetric.Dilation.back L) :=
  by
    apply (finite_cont ok clear κ amps).measurable.comp
    exact ((continuous_const (y:=L⁻¹)).smul (continuous_id (X:=Space))).measurable

end PlasmaLean.Circular.Construction.Flow.Persist.RelBackground
