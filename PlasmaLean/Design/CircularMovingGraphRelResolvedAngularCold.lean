/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularZ

/-! # Bounding the cold radial moments from the measured pressure and support -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Resolved.Onset.Velocity
open Flight.Species
variable {l : ℝ}


variable (b : Matched.Seed)

theorem R_int (l : ℝ) :
    Integrable (fun u => reciprocal b.mass l u * ‖u‖ ^ 2) b.law := by
  let := b.prob
  exact b.radial.integrable ((reciprocal_radial b.radial b.mass_pos l).continuous.mul (by fun_prop))

theorem cold_larger : Layer.R b.law b.mass 1 ≤ A b.law / b.mass := by
  rw [← b.cold,Layer.R,Layer.R]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply integral_mono (R_int b _) (R_int b _)
  intro u
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have g := b.mass_pos
  simp only [reciprocal,Collision.H,zero_smul,one_smul,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,add_zero,Real.sqrt_sq g.le]
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le g ((Real.le_sqrt g.le (by positivity)).mpr
    (le_add_of_nonneg_right (sq_nonneg _)))

theorem cold_upper (h : 510 ≤ b.mass)
    (s : ∀ᵐ u ∂b.law, shellK b.mass u ≤ 34) :
    A b.law / b.mass ≤ 544/510 * Layer.R b.law b.mass 1 := by
  rw [← b.cold,Layer.R,Layer.R,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  unfold radiusMoment
  rw [← integral_const_mul]
  apply integral_mono_ae (R_int b _) ((R_int b _).const_mul _)
  filter_upwards [s] with y k
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have g := b.mass_pos
  simp only [reciprocal,Collision.H,zero_smul,one_smul,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,add_zero,Real.sqrt_sq g.le]
  rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ g (by positivity)]
  unfold shellK at k
  linarith

end Resolved.Onset.Velocity

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
