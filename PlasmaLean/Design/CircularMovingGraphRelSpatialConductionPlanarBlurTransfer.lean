/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarTubeSupport

/-! # Convolution against a detector varying on the device scale -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}


variable {A J : Space → Space}

private theorem shifted_difference_integrable (m : Measurable J)
    (b : ∀ x, ‖J x‖ ≤ C) (c : Continuous A) (i : Integrable A) :
    Integrable (Function.uncurry fun x y =>
      weights y * (⟪J (y+x),A x⟫ - ⟪J x,A x⟫)) (volume.prod volume) := by
  have a := (i.norm.const_mul (C+C)).mul_prod weights_integrable
  have h : AEStronglyMeasurable (fun z : Space × Space =>
      ⟪J (z.2+z.1),A z.1⟫ - ⟪J z.1,A z.1⟫) (volume.prod volume) := by
    have k : AEStronglyMeasurable (fun z : Space × Space => A z.1) (volume.prod volume) :=
      (c.measurable.comp measurable_fst).aestronglyMeasurable
    exact (((m.comp (measurable_snd.add measurable_fst)).aestronglyMeasurable).inner k).sub
      ((m.comp measurable_fst).aestronglyMeasurable.inner k)
  refine a.mono' ((weights_cont.measurable.comp measurable_snd).aestronglyMeasurable.mul h) ?_
  filter_upwards with z
  simp only [Function.uncurry,norm_mul,Real.norm_eq_abs (weights _),abs_of_nonneg (weights_nonneg _)]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
    ((add_le_add ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (b _) (norm_nonneg _)))
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (b _) (norm_nonneg _)))).trans_eq
        (add_mul C C _).symm)) (weights_nonneg _)

theorem blur_difference (m : Measurable J) (b : ∀ x, ‖J x‖ ≤ C)
    (c : Continuous A) (i : Integrable A) :
    (∫ x, ⟪blur J x,A x⟫) - (∫ x, ⟪J x,A x⟫) =
      ∫ y, weights y * ∫ x, ⟪J x,A (x-y) - A x⟫ := by
  let f (x y : Space) := weights y * (⟪J (y+x),A x⟫ - ⟪J x,A x⟫)
  have j : Integrable (Function.uncurry f) (volume.prod volume) :=
    shifted_difference_integrable m b c i
  have bm : Measurable (blur J) := by
    let k (_ : Unit) := J
    have me : Measurable (Function.uncurry k) := m.comp measurable_snd
    have a := blur_meas me
    change Measurable ((Function.uncurry fun t => blur (k t)) ∘ (fun x : Space => ((),x)))
    exact a.comp (by fun_prop)
  rw [← integral_sub (int_pairing bm (blur_bound b) i) (int_pairing m b i)]
  refine Eq.trans (b := ∫ x, ∫ y, f x y) ?_ ?_
  · refine integral_congr_ae (.of_forall fun x => ?_)
    have h : Integrable (fun y => weights y * ⟪J (y+x),A x⟫) := by
      have y : Measurable (fun y => J (y+x)) :=
        m.comp (show Measurable (fun y : Space => y+x) by fun_prop)
      exact weights_integrable.mul_bdd (y.aestronglyMeasurable.inner aestronglyMeasurable_const)
        (.of_forall fun _ => (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (b _) (norm_nonneg _)))
    dsimp only [f]
    simp_rw [mul_sub]
    rw [integral_sub h (weights_integrable.mul_const _),integral_mul_const,weights_mass,
      one_mul,blur_scalar m b]
  rw [integral_integral_swap j]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have shifted : Measurable (fun x => J (y+x)) :=
    m.comp (show Measurable (fun x : Space => y+x) by fun_prop)
  dsimp only [f]
  rw [integral_const_mul,integral_sub (int_pairing shifted (fun _ => b _) i) (int_pairing m b i)]
  simp_rw [inner_sub_right]
  rw [integral_sub (int_pairing m b (i.comp_sub_right y)) (int_pairing m b i)]
  have eq : (∫ x, ⟪J (y+x),A x⟫) = ∫ x, ⟪J x,A (x-y)⟫ := by
    rw [← integral_add_left_eq_self (fun x => ⟪J x,A (x-y)⟫) y]
    simp
  rw [eq]

theorem blur_cost (m : Measurable J) (b : ∀ x, ‖J x‖ ≤ C)
    (c : Continuous A) (i : Integrable A)
    {S : Set Space} (k : IsCompact S) (off : ∀ᵐ x, x ∉ S → J x = 0)
    (shift : ∀ x y : Space, ‖y‖ ≤ 1 → ‖A (x-y) - A x‖ ≤ U) :
    |(∫ x, ⟪blur J x,A x⟫) - (∫ x, ⟪J x,A x⟫)| ≤ C * U * volume.real S := by
  rw [blur_difference m b c i,← Real.norm_eq_abs]
  let K := C * U * volume.real S
  have eq : (∫ y, weights y * K) = K := by rw [integral_mul_const,weights_mass,one_mul]
  refine (norm_integral_le_of_norm_le (weights_integrable.mul_const K) ?_).trans_eq eq
  filter_upwards with y
  rw [norm_mul,Real.norm_eq_abs (weights _),abs_of_nonneg (weights_nonneg _)]
  by_cases hy : weights y = 0
  · rw [hy,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ (weights_nonneg _)
  have h : ∀ᵐ x, x ∉ S → ⟪J x,A (x-y) - A x⟫ = 0 := off.mono fun x hx z => by
    rw [hx z,inner_zero_left]
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero h]
  refine norm_setIntegral_le_of_norm_le_const_ae k.measure_lt_top (.of_forall fun x => ?_)
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul (b x) (shift _ _ (weights_inside hy)) (norm_nonneg _) ((norm_nonneg _).trans (b x)))

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
