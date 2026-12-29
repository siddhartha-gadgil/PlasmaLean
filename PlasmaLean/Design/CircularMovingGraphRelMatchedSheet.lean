/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedKernelRegular

/-! # The Maxwell current from mollified finite sheets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Edge
namespace Mollifier
variable {μ : Measure Space} {Ω O : Set Space} {r s : ℝ} {x : Space}
variable {R : ℝ} {y n : Space}
variable {M : ℝ} {V : Space → Space}

/-- Surface measure of the union of the two sheets and their
jump density. In physical coordinates `r=w`; in reference coordinates
`r=w/L`. The area coefficient and jump bound remain the same. -/
structure Sheet (O : Set Space) (r M : ℝ) (μ : Measure Space) (V : Space → Space) :
    Prop where
  positive : 0 < M
  finite : IsFiniteMeasure μ
  measurable : Measurable V
  support : ∀ᵐ y ∂μ, y ∈ closure O
  jump : ∀ᵐ y ∂μ, ‖V y‖ ≤ M
  area : ∀ x, μ.real (closedBall x r) ≤ M * r^2

def sheetCurrent (r : ℝ) (μ : Measure Space) (V : Space → Space) (x : Space) :=
  ∫ y, density r (x-y) • V y ∂μ

theorem Sheet.integrable (h : Sheet O r M μ V) : Integrable V μ := by
  let _ := h.finite
  exact (integrable_const M).mono' h.measurable.aestronglyMeasurable h.jump

theorem Sheet.smooth (h : Sheet O r M μ V) (p : 0 < r) :
    ContDiff ℝ ∞ (sheetCurrent r μ V) :=
  (compact p).contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ).flip
    h.integrable.locallyIntegrable (Mollifier.smooth r)

theorem no_current {F : Set Space} (p : 0 < r) (t : ∀ᵐ y ∂μ, y ∈ F)
    (a : x ∉ thickening r F) : sheetCurrent r μ V x = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [t] with y e
  rw [zero p (show r ≤ ‖x-y‖ from le_of_not_gt fun d => a
    (mem_thickening_iff.mpr ⟨y,e,by rwa [dist_eq_norm]⟩)),zero_smul]
  rfl

def amplitude (M : ℝ) := factor * M^2

theorem amplitude_pos (p : 0 < M) : 0 < amplitude M := mul_pos factor_pos (by positivity)

theorem Sheet.estimate (h : Sheet O r M μ V) (p : 0 < r) (m : s ∈ Ioc (0:ℝ) 1)
    (e : r*(1-s) ≤ infDist x O) :
    r * ‖sheetCurrent r μ V x‖ ≤ amplitude M * tail s := by
  let _ := h.finite
  let f (y : Space) := density r (x-y) • V y
  have z : ∀ y ∉ closedBall x r, f y = 0 := by
    intro y b
    unfold f
    rw [zero p (show r ≤ ‖x-y‖ from le_of_not_ge fun d => b
      (by rwa [mem_closedBall,dist_comm,dist_eq_norm])),zero_smul]
  have g : ∀ᵐ y ∂μ.restrict (closedBall x r), ‖f y‖ ≤ factor / r^3 * tail s * M := by
    apply ae_restrict_of_ae
    filter_upwards [h.support,h.jump] with y hy gy
    have i : r*(1-s) ≤ ‖x-y‖ := by
      rw [← dist_eq_norm]
      apply e.trans
      rw [← infDist_closure]
      exact infDist_le_dist_of_mem hy
    unfold f
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (nonneg p _)]
    exact mul_le_mul (density_upper p m i) gy (norm_nonneg _) ((nonneg p _).trans
      (density_upper p m i))
  have a := norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top _ _) g
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero z] at a
  apply (mul_le_mul_of_nonneg_left a p.le).trans
  have t := tail_pos s
  have k := factor_pos
  have l := h.positive
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h.area x) (by positivity :
      0 ≤ factor / r^3 * tail s * M)) p.le).trans_eq
  unfold amplitude
  field_simp

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
