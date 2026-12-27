/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module


public import PlasmaLean.Design.CircularMovingGraphBurnThermalRate
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Differentiating the true velocity-selected fuel moments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Burn
open MeasureTheory Set Topology

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {q S : ℝ} {k : X × Y → ℝ} {u : ℝ → X → ℝ} {v : ℝ → Y → ℝ}



namespace Depletion
variable (d : Depletion μ ν q S k u v) {t : ℝ} {G : X → ℝ} {b : ℝ}
include d

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem survivor_norm (ht : t ∈ Icc 0 S) (x : X) : ‖u t x‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg ((d.du t ht).2 x)]
  exact d.upper ht x

omit [IsProbabilityMeasure ν] in
theorem survivor_continuous (m : Measurable G) (bd : ∀ x, ‖G x‖ ≤ b) :
    ContinuousOn (fun s => ∫ x, G x * u s x ∂μ) (Icc 0 S) := by
  apply continuousOn_of_dominated (F := fun s x => G x * u s x)
    (fun s hs => (m.mul (d.du s hs).1).aestronglyMeasurable)
    _ (integrable_const b)
  · exact ae_of_all _ fun x s hs =>
      ((d.loss₁ s hs x).const_mul (G x)).continuousAt.continuousWithinAt
  intro s hs
  exact ae_of_all _ fun x => by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (d.survivor_norm hs x)).trans (bd x)

theorem pair_norm (ht : t ∈ Icc 0 S) (bd : ∀ x, ‖G x‖ ≤ b) (z : X × Y) :
    ‖G z.1 * (k z * u t z.1 * v t z.2)‖ ≤ b * 16.9 := by
  simp only [norm_mul]
  have p := mul_le_of_le_one_right (mul_nonneg (norm_nonneg (k z)) (norm_nonneg (u t z.1)))
    (d.flip.survivor_norm ht z.2)
  have l : ‖k z‖ ≤ 16.9 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (d.range z).1]
    exact (d.range z).2
  apply mul_le_mul (bd _) (p.trans ((mul_le_of_le_one_right
    (norm_nonneg _) (d.survivor_norm ht z.1)).trans l))
    (by positivity) ((norm_nonneg _).trans (bd z.1))

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem pair_meas (ht : t ∈ Icc 0 S) (m : Measurable G) :
    Measurable (fun z : X × Y => G z.1 * (k z * u t z.1 * v t z.2)) :=
  (m.comp measurable_fst).mul ((d.kernel.mul ((d.du t ht).1.comp measurable_fst)).mul
    ((d.dv t ht).1.comp measurable_snd))

theorem derivative (ht : t ∈ Ioo 0 S) (m : Measurable G) (bd : ∀ x, ‖G x‖ ≤ b) :
    HasDerivAt (fun s => ∫ x, G x * u s x ∂μ)
      (-(q/2) * ∫ z, G z.1 * (k z * u t z.1 * v t z.2) ∂μ.prod ν) t := by
  let P := fun (s : ℝ) (z : X × Y) => G z.1 * (k z * u s z.1 * v s z.2)
  let D := fun s x => -(q/2) * ∫ y, P s (x,y) ∂ν
  have c : Icc 0 S ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have ct : t ∈ Icc 0 S := Ioo_subset_Icc_self ht
  have ip : Integrable (P t) (μ.prod ν) :=
    Integrable.of_bound (d.pair_meas ct m).aestronglyMeasurable _ (ae_of_all _ (d.pair_norm ct bd))
  rw [integral_prod _ ip,← integral_const_mul]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s x => G x * u s x)
    (F' := D) c (Filter.eventually_of_mem c fun s hs =>
      (m.mul (d.du s hs).1).aestronglyMeasurable)
    (Integrable.of_bound (m.mul (d.du t ct).1).aestronglyMeasurable b ?_)
    (stronglyMeasurable_const.mul (d.pair_meas ct m).stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    ?_ (integrable_const (‖-(q/2)‖ * (b*16.9))) ?_).2
  · exact ae_of_all _ fun x => by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (d.survivor_norm ct x)).trans (bd x)
  · apply ae_of_all
    intro x s hs
    unfold D
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply le_trans (norm_integral_le_integral_norm _)
    have i : Integrable (fun y => P s (x,y)) ν :=
      Integrable.of_bound ((d.pair_meas hs m).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable _
          (ae_of_all _ fun y => d.pair_norm hs bd (x,y))
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono i.norm (integrable_const (b*16.9)) (fun y => d.pair_norm hs bd (x,y))
  · apply ae_of_all
    intro x s hs
    convert (d.loss₁ s hs x).const_mul (G x) using 1
    unfold D P
    simp only [← mul_assoc]
    rw [show (fun y => G x * k (x,y) * u s x * v s y) =
      (fun y => G x * u s x * (k (x,y) * v s y)) by ext; ring, integral_const_mul]
    ring

end Depletion

end PlasmaLean.Circular.Construction.Flow.Persist.Burn
