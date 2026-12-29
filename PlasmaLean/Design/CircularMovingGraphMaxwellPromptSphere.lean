/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptForced
public import PlasmaLean.Design.CircularMovingGraphMaxwellCosineScale

/-! # The mean normal speed of an isotropic ray -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff Interval

namespace Prompt

open Real Vacuum

theorem sphere_area : sphereLaw.real univ = 4 * π := by
  have h := height (coordVec 0) (by simp [coordVec]) (f:=fun _ => (1:ℂ)) continuous_const
  rw [integral_const,intervalIntegral.integral_const,Complex.real_smul,Complex.real_smul] at h
  simp only [mul_one,Complex.ofReal_one,Complex.ofReal_add,sub_neg_eq_add] at h
  exact_mod_cast (show (sphereLaw.real univ : ℂ) = 4 * (π:ℂ) by linear_combination h)

/-- The angular average of the magnitude of the normal component is 1/2. -/
theorem speed {n : Space} (u : ‖n‖ = 1) :
    (∫ θ : Ray, |⟪n,(θ:Space)⟫| ∂sphereLaw) = 2 * π := by
  have b : (∫ x in (-1:ℝ)..1, |x|) = 1 := by
    have a : (∫ x in (-1:ℝ)..0, |x|) = ∫ x in (-1:ℝ)..0, -x :=
      intervalIntegral.integral_congr fun x hx => abs_of_nonpos
        (by rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 0)] at hx; exact hx.2)
    have d : (∫ x in (0:ℝ)..1, |x|) = ∫ x in (0:ℝ)..1, x :=
      intervalIntegral.integral_congr fun x hx => abs_of_nonneg
        (by rw [uIcc_of_le zero_le_one] at hx; exact hx.1)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (continuous_id'.abs.intervalIntegrable (-1:ℝ) 0)
      (continuous_id'.abs.intervalIntegrable 0 1),a,d,intervalIntegral.integral_neg,
      integral_id,integral_id]
    norm_num
  have h := height n u (f:=fun s => ((|s| : ℝ):ℂ)) (by fun_prop)
  rw [integral_complex_ofReal,intervalIntegral.integral_ofReal,b] at h
  rw [Complex.ofReal_one,mul_one] at h
  exact_mod_cast h

theorem antipodal {f : Ray → ℝ} (i : Integrable f sphereLaw) :
    (∫ θ : Ray, (f θ + f (-θ)) ∂sphereLaw) = 2 * ∫ θ, f θ ∂sphereLaw := by
  have p := Measure.measurePreserving_neg sphereLaw
  change (∫ θ : Ray, (f θ + (f ∘ Neg.neg) θ) ∂sphereLaw) = _
  rw [integral_add i ((p.integrable_comp_emb measurableEmbedding_neg).mpr i),two_mul]
  exact congrArg (_ + ·) (p.integral_comp measurableEmbedding_neg f)

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
