/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptSchedule

/-! # Release at a constant rate for a prescribed duration -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff Interval

namespace Prompt


/-- The probability law for a linear switch of positive duration. -/
def ramp (T : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (T⁻¹)) • volume.restrict (Icc 0 T)

theorem ramp_mass {T t : ℝ} (p : 0 < T) (q : t ∈ Icc 0 T) :
    (ramp T).real (Icc 0 t) = t / T := by
  rw [ramp,measureReal_def,smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr p.le),← measureReal_def,
    measureReal_restrict_apply measurableSet_Icc,inter_eq_self_of_subset_left
      (Icc_subset_Icc le_rfl q.2),Real.volume_real_Icc,sub_zero,max_eq_left q.1,div_eq_inv_mul]

theorem ramp_probability {T : ℝ} (p : 0 < T) : IsProbabilityMeasure (ramp T) := by
  constructor
  rw [ramp,smul_apply,smul_eq_mul,Measure.restrict_apply_univ,Real.volume_Icc,
    sub_zero,← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ p.ne',ENNReal.ofReal_one]

theorem ramp_duration {T t : ℝ} (p : 0 < T) (q : t ∈ Icc 0 T) :
    (∫ s in Icc 0 t, (ramp T).real (Icc 0 s)^2) = t^3/(3*T^2) := by
  calc
    _ = ∫ s in Icc 0 t, s^2 / T^2 := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [ramp_mass p ⟨hs.1,hs.2.trans q.2⟩,div_pow]
    _ = _ := by
      rw [integral_div,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le q.1,
        integral_pow]
      norm_num
      ring

theorem ramp_window {U : State} {D : ℝ} (h : reverse U = -U)
    (d : Tendsto (fun t => deficit U t/t) (𝓝[>] 0) (𝓝 D))
    {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ T : ℝ, t ≤ T →
      |‖electric (switched U (ramp T) t)‖^2 * T^2 / t^3 - D / 3| ≤ ε ∧
      |‖induction (switched U (ramp T) t)‖^2 * T^2 / t^3 - D / 3| ≤ ε := by
  filter_upwards [self_mem_nhdsWithin,release_schedule h d p] with t q b T r
  have pt : 0 < t := q
  have s := pt.trans_le r
  have i : t ∈ Icc 0 T := ⟨pt.le,r⟩
  have := ramp_probability s
  have v := b (ramp T)
  rw [ramp_mass s i,ramp_duration s i] at v
  have aux (x : ℝ) (u : |x - D * (t^3/(3*T^2))| ≤ ε*t*(t/T)^2) :
      |x*T^2/t^3-D/3| ≤ ε := by
    rw [abs_le] at u ⊢
    field_simp at u ⊢
    constructor <;> linarith
  exact ⟨aux _ v.1,aux _ v.2⟩

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
