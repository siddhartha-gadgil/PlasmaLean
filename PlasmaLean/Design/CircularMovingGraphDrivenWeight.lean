/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphLateralWindow

/-! # Localization and the driven field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Driven
open Fields MeasureTheory Set Filter Topology Real Metric

def weight (x : Space) := exp (-‖x‖)
structure Field where
  f : ℝ → Space → ℝ
  bound : ℝ
  nonneg : ∀ t x, 0 ≤ f t x
  upper : ∀ t x, f t x ≤ bound
  meas : Measurable (Function.uncurry f)

namespace Field
variable (a : Field)

def peak (t : ℝ) := essSup (fun x => weight x*a.f t x) volume

theorem pos (t x) : 0 ≤ weight x*a.f t x := mul_nonneg (exp_pos _).le (a.nonneg t x)

theorem bound_all (t x) : weight x*a.f t x ≤ a.bound :=
  (mul_le_of_le_one_left (a.nonneg _ _) (exp_le_one_iff.mpr (neg_nonpos.mpr
    (norm_nonneg _)))).trans (a.upper _ _)

theorem peak_upper (t : ℝ) : ∀ᵐ x, weight x*a.f t x ≤ a.peak t :=
  ae_le_essSup (isBoundedUnder_of_eventually_le (ae_of_all _ (a.bound_all t)))

theorem peak_min (t c : ℝ) (h : ∀ᵐ x, weight x*a.f t x ≤ c) : a.peak t ≤ c :=
  essSup_le_of_ae_le c h (IsBoundedUnder.isCoboundedUnder_le ⟨0,ae_of_all _ (a.pos t)⟩)

theorem peak_nonneg (t : ℝ) : 0 ≤ a.peak t := by
  obtain ⟨x,hx⟩ := (a.peak_upper t).exists
  exact (a.pos t x).trans hx

theorem peak_meas : Measurable a.peak := by
  apply measurable_of_Iic
  intro c
  have m := measurable_measure_prodMk_left (ν := (volume : Measure Space))
    (measurableSet_le ((show Measurable (fun p : ℝ × Space => weight p.2) by
      unfold weight; fun_prop).mul a.meas) (measurable_const (a := c))).compl
  have e : a.peak ⁻¹' Iic c =
      {s | (volume : Measure Space) {x | ¬ weight x*a.f s x ≤ c} = 0} := by
    ext s
    change a.peak s ≤ c ↔ volume {x | ¬ weight x*a.f s x ≤ c} = 0
    rw [← ae_iff]
    exact ⟨fun h => (a.peak_upper s).mono fun _ q => q.trans h,a.peak_min s c⟩
  rw [e]
  exact m (measurableSet_singleton 0)

theorem integrable (T : ℝ) : IntegrableOn a.peak (Icc 0 T) := by
  refine (integrable_const a.bound).mono' a.peak_meas.aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_eq_abs,abs_of_nonneg (a.peak_nonneg _)]
  exact a.peak_min t _ (ae_of_all _ (a.bound_all t))

/-- The angular average convolved with both smoothing kernels is
absolutely continuous and supported within the displacement radius. -/
def Kernel (μ : Measure Space) (x : Space) (R : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ μ ≪ volume ∧ ∀ᵐ y ∂μ, ‖y-x‖ ≤ R

theorem average {μ : Measure Space} {x : Space} {R : ℝ}
    (k : Kernel μ x R) (s : ℝ) :
    weight x * (∫ y, a.f s y ∂μ) ≤ exp R*a.peak s := by
  have := k.1
  rw [← integral_const_mul]
  refine le_trans (integral_mono_of_nonneg (ae_of_all μ fun y => mul_nonneg (show 0 ≤ weight x from (exp_pos _).le) (a.nonneg s y))
    (integrable_const (exp R*a.peak s)) ?_) (by simp)
  filter_upwards [k.2.2,k.2.1.ae_le (a.peak_upper s)] with y h m
  have l : weight x ≤ exp R*weight y := by
    rw [weight,weight,← exp_add,exp_le_exp]
    linarith [norm_sub_norm_le y x]
  exact (mul_le_mul_of_nonneg_right l (a.nonneg _ _)).trans
    (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left m (exp_pos _).le)
end Field

end PlasmaLean.Circular.Construction.Flow.Persist.Driven
