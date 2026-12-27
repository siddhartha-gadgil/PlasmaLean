/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnCorrelationAverage
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-! # Gaussian correlation under independent rotations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open Fields Set MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace


variable {f : Space → ℝ} {t : ℝ}

private theorem mix_twice (ht : t^2 ≤ 1) (x : Space) :
    ∃ a b : ℝ, a^2+b^2=1 ∧ ∀ y z : Space,
      t • (t • x + √(1-t^2) • y) + √(1-t^2) • z =
      t^2 • x + √(1-(t^2)^2) • (a • y + b • z) := by
  have p : 0 < √(1+t^2) := by positivity
  refine ⟨t/√(1+t^2),1/√(1+t^2),?_,?_⟩
  · rw [div_pow,div_pow,sq_sqrt (by positivity)]
    field_simp
    ring
  intro y z
  rw [show 1-(t^2)^2 = (1-t^2)*(1+t^2) by ring,sqrt_mul (sub_nonneg.mpr ht),
    smul_add,smul_add,← mul_smul,← mul_smul,← mul_smul,← mul_smul,
    show √(1-t^2)*√(1+t^2)*(t/√(1+t^2)) = t*√(1-t^2) by field_simp,
    show √(1-t^2)*√(1+t^2)*(1/√(1+t^2)) = √(1-t^2) by field_simp,
    sq t,add_assoc]

theorem mixMean_twice (mf : Measurable f) (if' : Integrable f standard) (ht : t^2 ≤ 1) :
    mixMean t (mixMean t f) =ᵐ[standard] mixMean (t^2) f := by
  have it := (mix_preserves (mix_unit (show (t^2)^2 ≤ 1 by nlinarith [sq_nonneg t]))).integrable_comp_of_integrable if'
  filter_upwards [it.prod_right_ae] with x hx
  obtain ⟨a,b,u,e⟩ := mix_twice ht x
  let g : Space → ℝ := fun z => f (t^2 • x + √(1-(t^2)^2) • z)
  have ig : Integrable g standard := hx
  have m : Measurable g := by unfold g; fun_prop
  have w := mix_integral u m
  have iw : Integrable (fun p : Space × Space => g (a • p.1 + b • p.2)) (standard.prod standard) :=
    (mix_preserves u).integrable_comp_of_integrable ig
  rw [integral_prod _ iw] at w
  unfold mixMean
  simp_rw [e]
  exact w

theorem correlation_mean (f : Space → ℝ) (t : ℝ) :
    correlation f t = ∫ x, f x * mixMean t f x ∂standard := by
  simp only [correlation,mixMean,integral_const_mul]

theorem correlation_one (f : Space → ℝ) :
    correlation f 1 = ∫ x, f x ^ 2 ∂standard := by
  simp [correlation,pow_two]

theorem correlation_square_mean (mf : Measurable f) (sf : Integrable (fun x => f x ^ 2) standard)
    (ht : t^2 ≤ 1) : correlation f (t^2) = ∫ x, mixMean t f x ^ 2 ∂standard := by
  have i := (memLp_two_iff_integrable_sq mf.aestronglyMeasurable).mpr sf
  have e : (fun x => f x * mixMean t (mixMean t f) x) =ᵐ[standard]
      (fun x => f x * mixMean (t^2) f x) := by
    filter_upwards [mixMean_twice mf (i.integrable (by norm_num)) ht] with x hx
    rw [hx]
  rw [correlation_mean, ← integral_congr_ae e]
  rw [mixMean_symm mf sf (mixMean_meas mf t) (mixMean_sq mf sf ht) ht]
  simp only [pow_two]

theorem correlation_sq (mf : Measurable f) (sf : Integrable (fun x => f x ^ 2) standard)
    (ht : t^2 ≤ 1) :
    correlation f t ^ 2 ≤ correlation f 1 * correlation f (t^2) := by
  rw [correlation_one,correlation_square_mean mf sf ht,correlation_mean]
  exact TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    ((memLp_two_iff_integrable_sq mf.aestronglyMeasurable).mpr sf)
    ((memLp_two_iff_integrable_sq (mixMean_meas mf t).aestronglyMeasurable).mpr
      (mixMean_sq mf sf ht))

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
