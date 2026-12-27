/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphTransverseWeight

/-! # Weighted tangential averages of retarded fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Cone
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

theorem Box.col_meas (f : Box) : Measurable (Function.uncurry f.column) := by
  have m : Measurable (fun p : (ℝ × ℝ) × Tangent => beta p.2 * f.val p.1.1 p.1.2 p.2) :=
    ((show Continuous beta by unfold beta; fun_prop).measurable.comp measurable_snd).mul
      (f.meas.comp (by fun_prop : Measurable (fun p : (ℝ × ℝ) × Tangent => (p.1.1,p.1.2,p.2))))
  exact m.stronglyMeasurable.integral_prod_right' (ν := volume) |>.measurable

variable {ι : Type*} [MeasurableSpace ι] {μ : Measure ι} [IsFiniteMeasure μ]
    (f : Box) {z : ι → ℝ × ℝ} {y : ι → Tangent}

theorem Box.col_integrable (m : Measurable z) :
    Integrable (fun u => f.column (z u).1 (z u).2) μ := by
  refine (integrable_const ((∫ x, beta x)*f.bound)).mono'
    (f.col_meas.comp m).aestronglyMeasurable ?_
  filter_upwards with u
  change ‖f.column (z u).1 (z u).2‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (f.col_pos _ _)]
  exact f.col_bdd _ _

theorem tangential_Fubini (mz : Measurable z) (my : Measurable y)
    {T : ℝ} (dist : ∀ᵐ u ∂μ, ‖y u‖ ≤ T) :
    let a := fun x u => f.val (z u).1 (z u).2 (x+y u)
    Integrable (fun x => beta x * (∫ u, a x u ∂μ)) ∧
    (∫ x, beta x * (∫ u, a x u ∂μ)) ≤ exp T*(∫ u, f.column (z u).1 (z u).2 ∂μ) := by
  intro a
  let g := fun x u => beta x * a x u
  have m : Measurable (Function.uncurry g) :=
    ((show Continuous beta by unfold beta; fun_prop).measurable.comp measurable_fst).mul
      (f.meas.comp (((mz.comp measurable_snd).fst).prodMk
        (((mz.comp measurable_snd).snd).prodMk (measurable_fst.add (my.comp measurable_snd)))))
  have i : Integrable (Function.uncurry g) (volume.prod μ) := by
    refine ((beta_integrable.mul_const f.bound).comp_fst μ).mono' m.aestronglyMeasurable ?_
    filter_upwards with p
    have h : 0 ≤ beta p.1 := (exp_pos _).le
    change ‖beta p.1 * f.val (z p.2).1 (z p.2).2 (p.1+y p.2)‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg
      (mul_nonneg h (f.nonneg _ _ _))]
    exact mul_le_mul_of_nonneg_left (f.le _ _ _) h
  simp_rw [← integral_const_mul]
  refine ⟨i.integral_prod_left,?_⟩
  rw [integral_integral_swap i]
  apply integral_mono_ae i.integral_prod_right ((f.col_integrable mz).const_mul _)
  filter_upwards [dist] with u hu
  exact col_translate (f.section_meas (z u).1 (z u).2) (f.nonneg _ _) (f.le _ _) hu

end PlasmaLean.Circular.Construction.Flow.Persist.Cone
