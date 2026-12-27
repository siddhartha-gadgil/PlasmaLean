/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnCausalTrace

/-! # Causal time smoothing of traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Causal
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open scoped Convolution
open scoped RealInnerProductSpace ContDiff

variable {T x κ : ℝ} {f D : ℝ → ℝ}

def joint (f : ℝ → ℝ) (κ : ℝ) (z : ℝ × ℝ) :=
  bump κ z.1 * (f (z.2-z.1-κ) - f z.2)

theorem joint_int (i : Integrable f) (p : 0 < κ) :
    Integrable (joint f κ) := by
  have b : Integrable (bump κ : ℝ → ℝ) :=
    (bump_smooth κ).continuous.integrable_of_hasCompactSupport (bump_compact p)
  have a := (measurePreserving_prod_sub (volume : Measure ℝ) volume).integrable_comp_of_integrable
    (b.mul_prod (i.comp_sub_right κ))
  have e : joint f κ = (fun z => bump κ z.1 * f (z.2-z.1-κ)) -
      (fun z => bump κ z.1 * f z.2) := by ext z; simp [joint,mul_sub]
  rw [e]
  exact a.sub (b.mul_prod i)

def delay (f : ℝ → ℝ) (κ t : ℝ) := ∫ s, f s * atCenter κ (t-κ) s

theorem delay_difference (i : Integrable f) (p : 0 < κ) (t : ℝ) :
    delay f κ t - f t = ∫ u, joint f κ (u,t) := by
  have b : Integrable (bump κ : ℝ → ℝ) :=
    (bump_smooth κ).continuous.integrable_of_hasCompactSupport (bump_compact p)
  have c := (bump_compact p).convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ)
    i.locallyIntegrable (bump_smooth κ).continuous (t-κ)
  change Integrable (fun s => f s * bump κ (t-κ-s)) at c
  have e := c.comp_sub_left (t-κ)
  simp only [sub_sub_cancel] at e
  unfold delay atCenter
  rw [← integral_sub_left_eq_self (fun s => f s * bump κ (t-κ-s)) volume (t-κ)]
  have j : (∫ u : ℝ, bump κ u * f t) = f t := by rw [integral_mul_const,bump_integral p,one_mul]
  simp only [sub_sub_cancel]
  nth_rw 1 [← j]
  rw [← integral_sub e (b.mul_const (f t))]
  apply integral_congr_ae
  filter_upwards with u
  simp only [joint,sub_right_comm t κ u]; ring

theorem delay_bound (i : Integrable f) (p : 0 < κ) :
    (∫ t, ‖delay f κ t - f t‖) ≤
      ∫ u, bump κ u * ∫ t, ‖f (t-(u+κ)) - f t‖ := by
  have m := joint_int i p
  refine (integral_mono_of_nonneg (ae_of_all _ fun t => norm_nonneg _)
    m.norm.integral_prod_right ?_).trans_eq ?_
  · filter_upwards with t
    rw [delay_difference i p]
    exact norm_integral_le_integral_norm _
  rw [← integral_prod_symm _ m.norm,integral_prod _ m.norm]
  simp only [joint,norm_mul,Real.norm_of_nonneg (bump_nonneg p _),sub_add_eq_sub_sub,
    integral_const_mul]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Causal
