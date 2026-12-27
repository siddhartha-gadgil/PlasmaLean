/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module


public import PlasmaLean.Design.CircularMovingGraphBurnCount

/-! # Survivor bounds derived from the two interacting fuel equations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Burn
open MeasureTheory Set

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {q S : ℝ} {k : X × Y → ℝ} {u : ℝ → X → ℝ} {v : ℝ → Y → ℝ}

/-- A nonnegative velocity-resolved solution for the two surviving fractions.
The measure on each factor is its initial fuel probability. -/
structure Depletion (μ : Measure X) (ν : Measure Y) (q S : ℝ)
    (k : X × Y → ℝ) (u : ℝ → X → ℝ) (v : ℝ → Y → ℝ) : Prop where
  scale : q ∈ Icc 0.009 0.01
  duration : S ∈ Icc 0 10
  kernel : Measurable k
  range : ∀ z, k z ∈ Icc 0 16.9
  average : (∫ z, k z ∂μ.prod ν) ∈ Ico 2.54 2.71
  second : (∫ z, k z ^ 2 ∂μ.prod ν) ≤ 27
  du : ∀ t ∈ Icc 0 S, Measurable (u t) ∧ ∀ x, 0 ≤ u t x
  dv : ∀ t ∈ Icc 0 S, Measurable (v t) ∧ ∀ y, 0 ≤ v t y
  init₁ : ∀ x, u 0 x = 1
  init₂ : ∀ y, v 0 y = 1
  loss₁ : ∀ t ∈ Icc 0 S, ∀ x, HasDerivAt (fun r => u r x)
    (-(q/2) * u t x * ∫ y, k (x,y) * v t y ∂ν) t
  loss₂ : ∀ t ∈ Icc 0 S, ∀ y, HasDerivAt (fun r => v r y)
    (-(q/2) * v t y * ∫ x, k (x,y) * u t x ∂μ) t

private theorem squeeze {w b : ℝ → ℝ} (initial : w 0 = 1) (pos : ∀ t ∈ Icc 0 S, 0 ≤ b t)
    (sol : ∀ t ∈ Icc 0 S, HasDerivAt w (-(b t) * w t) t)
    (pw : ∀ t ∈ Icc 0 S, 0 ≤ w t) {t : ℝ} (ht : t ∈ Icc 0 S) : w t ≤ 1 := by
  have mono : AntitoneOn w (Icc 0 S) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
    · exact fun r hr => (sol r hr).continuousAt.continuousWithinAt
    · exact fun r hr => (sol r (interior_subset hr)).differentiableAt.differentiableWithinAt
    · intro r hr
      have hh := interior_subset hr
      rw [(sol r hh).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pos r hh)) (pw r hh)
  exact (mono (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1).trans_eq initial

private theorem integrating_factor {w b : ℝ → ℝ} {K : ℝ}
    (initial : w 0 = 1) (upper : ∀ t ∈ Icc 0 S, b t ≤ K)
    (sol : ∀ t ∈ Icc 0 S, HasDerivAt w (-(b t) * w t) t)
    (pw : ∀ t ∈ Icc 0 S, 0 ≤ w t) {t : ℝ} (ht : t ∈ Icc 0 S) :
    Real.exp (-(K*t)) ≤ w t := by
  let g := fun s => Real.exp (K*s)*w s
  have d (s) (hs : s ∈ Icc 0 S) : ∃ r, HasDerivAt g r s ∧ 0 ≤ r := by
    refine ⟨_, (((hasDerivAt_id' s).const_mul K).exp.mul (sol s hs)), ?_⟩
    convert mul_nonneg (Real.exp_pos (K*s)).le
      (mul_nonneg (sub_nonneg.mpr (upper s hs)) (pw s hs)) using 1
    ring
  have mono : MonotoneOn g (Icc 0 S) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
    · exact fun s hs => (d s hs).choose_spec.1.continuousAt.continuousWithinAt
    · exact fun s hs =>
        (d s (interior_subset hs)).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro s hs
      obtain ⟨_,g,p⟩ := d s (interior_subset hs)
      rwa [g.deriv]
  have a := mono (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  simpa [g,initial,Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos (K*t)),mul_comm] using a

namespace Depletion
variable (d : Depletion μ ν q S k u v)
include d

theorem flip : Depletion ν μ q S (fun z => k z.swap) v u := by
  have swap (f : X × Y → ℝ) :
      (∫ z, f z.swap ∂ν.prod μ) = ∫ z, f z ∂μ.prod ν :=
    integral_prod_swap f
  refine ⟨d.scale,d.duration,d.kernel.comp measurable_swap,fun z => d.range _,
    ?_,?_,d.dv,d.du,d.init₂,d.init₁,d.loss₂,d.loss₁⟩
  · rw [swap k]; exact d.average
  · rw [swap (fun z => k z ^ 2)]
    exact d.second

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem upper {t : ℝ} (ht : t ∈ Icc 0 S) (x : X) : u t x ≤ 1 := by
  have a : 0 ≤ q/2 := by linarith [d.scale.1]
  apply squeeze (w := fun s => u s x)
    (b := fun s => q/2 * ∫ y, k (x,y) * v s y ∂ν)
    (d.init₁ x) (fun s hs => mul_nonneg a (integral_nonneg fun y =>
      mul_nonneg (d.range _).1 ((d.dv s hs).2 y))) _ (fun s hs => (d.du s hs).2 x) ht
  intro s hs
  convert d.loss₁ s hs x using 1
  ring

theorem lower {t : ℝ} (ht : t ∈ Icc 0 S) (x : X) :
    Real.exp (-(q*t/2)*(∫ y, k (x,y) ∂ν)) ≤ u t x := by
  rw [show -(q*t/2)*(∫ y, k (x,y) ∂ν) = -(q/2*(∫ y, k (x,y) ∂ν)*t) by ring]
  apply integrating_factor (w := fun s => u s x)
    (b := fun s => q/2 * ∫ y, k (x,y) * v s y ∂ν)
    (d.init₁ x) _ _ (fun s hs => (d.du s hs).2 x) ht
  · intro s hs
    have ik : Integrable (fun y => k (x,y)) ν :=
      Integrable.of_bound (d.kernel.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (16.9:ℝ) (ae_of_all _ fun y => by
          simp only [Real.norm_eq_abs,abs_of_nonneg (d.range _).1]
          exact (d.range _).2)
    have iv := ik.mul_bdd (d.dv s hs).1.aestronglyMeasurable
      (c := 1) (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs,abs_of_nonneg ((d.dv s hs).2 y)]
        exact d.flip.upper hs y)
    exact mul_le_mul_of_nonneg_left (integral_mono iv ik (fun y =>
      mul_le_of_le_one_right (d.range _).1 (d.flip.upper hs y))) (by linarith [d.scale.1])
  · intro s hs
    convert d.loss₁ s hs x using 1
    ring

end Depletion

end PlasmaLean.Circular.Construction.Flow.Persist.Burn
