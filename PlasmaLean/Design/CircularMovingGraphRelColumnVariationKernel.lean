/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnVariationDirection

/-! # Ball averages and the differentiated two-point kernel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

namespace Variation

variable {η ε L M : ℝ} {v : ℝ → ℝ} {F K : Y → ℝ}
local instance : (volume : Measure Y).IsAddHaarMeasure := by
  change ((volume : Measure ℝ).prod (volume : Measure Space)).IsAddHaarMeasure
  infer_instance

/-- The displacement space has real dimension four. This convention
leaves the volume of the unit ball in the comparison constant. -/
def ballKernel (η : ℝ) : Y → ℝ :=
  (closedBall (0:Y) η).indicator fun _ => 1 / η^4

theorem kernel_ball (p : 0 < η) : KernelAt η (ballKernel η) := by
  have u := Translate.envelope_shrinks zero_le_one
  exact ⟨u.measurable η p,u.integrable η p,u.nonneg η p,u.off η p⟩

theorem ball_mass (p : 0 < η) :
    (∫ y, ballKernel η y) = volume.real (ball (0:Y) 1) := by
  have dim : Module.finrank ℝ Y = 4 := by simp [Y,Space,Module.finrank_prod]
  rw [ballKernel,integral_indicator measurableSet_closedBall,setIntegral_const,
    smul_eq_mul,Measure.addHaar_real_closedBall _ _ p.le,dim]
  field_simp

theorem Slot.ball_bound (f : Slot L M F) (h : Weight ε v) (p : 0 < η)
    (q : η ≤ ε) (l : ε ≤ 1) :
    Integrable (pair η v F (ballKernel η)) ∧
      (∫ x, pair η v F (ballKernel η) x) ≤
        slope * volume.real (ball (0:Y) 1) * A η v F := by
  have k := kernel_ball p
  exact ⟨(f.pair_formula h p q l k).1,by simpa only [ball_mass p] using f.replace h p q l k⟩

def derivKernel (η : ℝ) (s : Y) := η * ‖fderiv ℝ (rectangle η η) s‖

theorem kernel_deriv (p : 0 < η) : KernelAt η (derivKernel η) := by
  have c : Continuous (derivKernel η) :=
    continuous_const.mul ((rectangle_smooth _ _).continuous_fderiv (by simp)).norm
  have k := ((rectangle_compact p p).fderiv ℝ).norm
  refine ⟨c.measurable,c.integrable_of_hasCompactSupport k.mul_left,
    fun _ => mul_nonneg p.le (norm_nonneg _),?_⟩
  intro s h
  have d := Translate.rectangle_deriv_off (a:=1) one_pos le_rfl p h
  rw [one_mul] at d
  rw [derivKernel,d,norm_zero,mul_zero]

theorem deriv_mass :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ η > 0, (∫ s, derivKernel η s) ≤ B := by
  obtain ⟨C,c,d⟩ := Translate.rectangle_deriv_bound
  have b := Translate.envelope_shrinks (show 0 ≤ C+C by positivity)
  refine ⟨_,b.bound,fun η p => ?_⟩
  apply le_trans _ (b.mass η p)
  apply integral_mono (kernel_deriv p).int (b.integrable η p)
  intro s
  by_cases h : η < ‖s‖
  · rw [(kernel_deriv p).off s h,b.off η p s h]
  rw [Translate.envelope,indicator_of_mem (mem_closedBall_zero_iff.mpr (not_lt.mp h))]
  have g : ‖fderiv ℝ (rectangle η η) s‖ ≤ (C+C) / η^5 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    rw [Real.norm_eq_abs]
    refine (d η η p p s x).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left (norm_snd_le _) (by positivity))
      (mul_le_mul_of_nonneg_left (norm_fst_le _) (by positivity))).trans_eq ?_
    field_simp
  exact (mul_le_mul_of_nonneg_left g p.le).trans_eq (by field_simp)

theorem derivative_control :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {η ε L M : ℝ} {v : ℝ → ℝ} {F : Y → ℝ},
      Slot L M F → Weight ε v → 0 < η → η ≤ ε → ε ≤ 1 →
      Integrable (pair η v F (derivKernel η)) ∧
        (∫ x, pair η v F (derivKernel η) x) ≤ B * A η v F := by
  obtain ⟨C,c,h⟩ := deriv_mass
  refine ⟨slope*C,mul_nonneg slope_pos.le c,?_⟩
  intro η ε L M v F f m p q l
  exact ⟨(f.pair_formula m p q l (kernel_deriv p)).1,
    (f.replace m p q l (kernel_deriv p)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h _ p) slope_pos.le)
        (A_nonneg m p F))⟩

end Variation
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
