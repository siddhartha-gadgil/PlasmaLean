/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnRimEstimates

/-! # Spatial and radial cutoffs in the two-point entropy estimate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Rim
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species
open Absorption Radial

variable {η ε z L P M : ℝ} {F : Y → ℝ} {v : ℝ → ℝ}

def distant (z : ℝ) : ℝ → ℝ := {x | z ≤ |x|}.indicator beta

theorem distant_int (z : ℝ) : Integrable (distant z) :=
  beta_integrable.indicator (measurableSet_le measurable_const (by fun_prop))

theorem distant_pos (z x : ℝ) : 0 ≤ distant z x :=
  indicator_nonneg (fun y _ => (beta_pos y).le) x

theorem remote (h : 0 < η) :
    ∃ z : ℝ, 1/η ≤ z ∧ (∫ u, distant z u) ≤ η := by
  have t : Tendsto (fun z : ℝ => ∫ u, distant z u) atTop (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence beta
      (Eventually.of_forall fun z => (distant_int z).aestronglyMeasurable)
      _ beta_integrable
    · filter_upwards with x
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop |x|] with z hz
      exact (indicator_of_notMem (show x ∉ {y | z ≤ |y|} from hz.not_ge) beta).symm
    filter_upwards with z
    filter_upwards with x
    rw [Real.norm_of_nonneg (distant_pos z x)]
    exact indicator_le_self' (fun y _ => (beta_pos y).le) _
  simp only [integral_zero] at t
  exact ((eventually_ge_atTop (1/η)).and (t.eventually (ge_mem_nhds h))).exists

def little (η : ℝ) (v : ℝ → ℝ) :=
  (ball (0:Space) (4*η)).indicator (fun p => v ‖p‖)

theorem little_mass (h : 0 < η) (s : η < 1) (e : 0 < ε) (w : Variation.Weight ε v) :
    Integrable (little η v) ∧ (∫ p, little η v p) ≤ 4*η*(surface + surface*(4^2/2)) := by
  have i : IntegrableOn (fun y : Space => v ‖y‖) (closedBall 0 (4*η)) :=
    ((w.cont e).comp continuous_norm).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:Space) _)
  refine ⟨(i.mono_set ball_subset_closedBall).integrable_indicator measurableSet_ball,?_⟩
  rw [little,integral_indicator measurableSet_ball]
  have := surface_nonneg
  rcases w with rfl|rfl
  · exact (weight_mass e (show 0 ≤ 4*η by positivity)).trans
      (by linarith [mul_nonneg this h.le])
  have m : IntegrableOn (fun _ : Space => (1:ℝ)) (ball 0 (4*η)) :=
    integrableOn_const measure_ball_lt_top.ne
  have b := (floor_integrable (4*η)).const_mul (4*η)
  apply (integral_mono_ae m b ?_).trans
  · rw [integral_const_mul,floor_mass (by positivity)]
    have a : (4*η)^2 ≤ (4:ℝ)^2 := by gcongr; linarith
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le this (by gcongr)) (by positivity)
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae (show ∀ᵐ x : Space, x ≠ 0 by simp [ae_iff])] with x hx nx
  rw [mul_one_div]
  exact (one_le_div (norm_pos_iff.mpr nx)).mpr (mem_ball_zero_iff.mp hx).le

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Rim
