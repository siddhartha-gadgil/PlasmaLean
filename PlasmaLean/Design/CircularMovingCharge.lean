/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingVacuumLayer

/-! # A continuous divergence primitive on the angular cell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.SmoothBoundary
open Set Fields MeasureTheory Real Construction.Flow.Persist

private theorem line_parts {f : ℝ → ℝ} (cf : Continuous f)
    (zero : (∫ t in (0:ℝ)..2*π, f t) = 0) {g h : ℝ → Space}
    (dg : ∀ t, HasDerivAt g (h t) t) (ch : Continuous h) :
    (∫ t in (0:ℝ)..2*π, f t • g t) =
    ∫ t in (0:ℝ)..2*π, (-(∫ s in (0:ℝ)..t, f s)) • h t := by
  have de (x : ℝ) : HasDerivAt (fun t => ∫ s in (0:ℝ)..t, f s) (f x) x :=
    (cf.integral_hasStrictDerivAt 0 x).hasDerivAt
  simp only [neg_smul, intervalIntegral.integral_neg]
  rw [intervalIntegral.integral_smul_deriv_eq_deriv_smul (fun t _ => de t) (fun t _ => dg t)
    (cf.intervalIntegrable _ _) (ch.intervalIntegrable _ _)]
  simp [zero]

theorem charge_integrable {f : AnglePoint → Space} (cf : Continuous f) :
    Integrable f cellMeasure := by
  rw [cellMeasure,Measure.prod_restrict]
  exact (cf.continuousOn.integrableOn_compact (μ := volume.prod volume)
    (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private theorem charge_split {f : AnglePoint → ℝ} (cf : Continuous f)
    (zero : (∫ q, f q ∂cellMeasure) = 0) :
    ∃ u v : AnglePoint → ℝ, Continuous u ∧ Continuous v ∧
      (∀ q, f q = u q + v q) ∧ (∀ y, (∫ x in (0:ℝ)..2*π, u (x,y)) = 0) ∧
      (∀ x, (∫ y in (0:ℝ)..2*π, v (x,y)) = 0) := by
  let m := fun y => (∫ x in (0:ℝ)..2*π, f (x,y)) / (2*π)
  have cm : Continuous m :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y x => f (x,y)) (μ := volume) (cf.comp continuous_swap) 0 (2*π)).div_const _
  have cv := cm.comp (continuous_snd (X := ℝ))
  refine ⟨fun q => f q - m q.2, fun q => m q.2, cf.sub cv, cv, fun q => (sub_add_cancel _ _).symm, ?_, ?_⟩
  · intro y
    change (∫ x in (0:ℝ)..2*π, f (x,y) - m y) = 0
    erw [intervalIntegral.integral_sub ((cf.comp (continuous_id.prodMk (continuous_const
      (y := y)))).intervalIntegrable _ _) intervalIntegrable_const, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_div_cancel₀ _ two_pi_pos.ne', sub_self]
  · intro x
    unfold cellMeasure at zero
    rw [integral_prod_symm _ (cell_integrable cf)] at zero
    simp only [m,intervalIntegral.integral_of_le two_pi_pos.le,integral_div,zero,zero_div]

/-- A neutral surface density pairs with a vector field through first derivatives alone.
Each primitive vanishes at both endpoints of the coordinate in which it is integrated. -/
theorem charge_parts {f : AnglePoint → ℝ} (cf : Continuous f)
    (zero : (∫ q, f q ∂cellMeasure) = 0) :
    ∃ a b : AnglePoint → ℝ, Continuous a ∧ Continuous b ∧
      ∀ g : AnglePoint → Space, ContDiff ℝ 1 g →
        (∫ q, f q • g q ∂cellMeasure) =
        ∫ q, a q • fderiv ℝ g q (1,0) + b q • fderiv ℝ g q (0,1) ∂cellMeasure := by
  obtain ⟨u,v,cu,cv,split,zu,zv⟩ := charge_split cf zero
  let a := fun q : AnglePoint => -(∫ t in (0:ℝ)..q.1, u (t,q.2))
  let b := fun q : AnglePoint => -(∫ t in (0:ℝ)..q.2, v (q.1,t))
  have ca : Continuous a :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun q : AnglePoint => fun t => u (t,q.2)) (μ := volume) (a₀ := 0)
      (cu.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))) continuous_fst).neg
  have cb : Continuous b :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun q : AnglePoint => fun t => v (q.1,t)) (μ := volume) (a₀ := 0)
      (cv.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)) continuous_snd).neg
  refine ⟨a,b,ca,cb,?_⟩
  intro g cg
  have dg := cg.differentiable one_ne_zero
  have cd (w : AnglePoint) : Continuous (fun q => fderiv ℝ g q w) :=
    (cg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  simp_rw [split,add_smul]
  erw [integral_add (charge_integrable (cu.smul cg.continuous))
    (charge_integrable (cv.smul cg.continuous)),
    integral_add (charge_integrable (ca.smul (cd (1,0)))) (charge_integrable (cb.smul (cd (0,1))))]
  congr 1
  · erw [integral_prod_symm _ (charge_integrable (cu.smul cg.continuous)),
      integral_prod_symm _ (charge_integrable (ca.smul (cd (1,0))))]
    apply integral_congr_ae
    filter_upwards with y
    have e := line_parts (f := fun t => u (t,y)) (cu.comp (continuous_id.prodMk continuous_const))
      (zu y) (g := fun t => g (t,y)) (h := fun t => fderiv ℝ g (t,y) (1,0))
      (fun t => (dg (t,y)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y)))
      ((cd (1,0)).comp (continuous_id.prodMk continuous_const))
    rw [intervalIntegral.integral_of_le two_pi_pos.le,
      intervalIntegral.integral_of_le two_pi_pos.le] at e
    exact e
  · erw [integral_prod _ (charge_integrable (cv.smul cg.continuous)),
      integral_prod _ (charge_integrable (cb.smul (cd (0,1))))]
    apply integral_congr_ae
    filter_upwards with x
    have e := line_parts (f := fun t => v (x,t)) (cv.comp (continuous_const.prodMk continuous_id))
      (zv x) (g := fun t => g (x,t)) (h := fun t => fderiv ℝ g (x,t) (0,1))
      (fun t => (dg (x,t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t)))
      ((cd (0,1)).comp (continuous_const.prodMk continuous_id))
    rw [intervalIntegral.integral_of_le two_pi_pos.le,
      intervalIntegral.integral_of_le two_pi_pos.le] at e
    exact e

end PlasmaLean.Circular.CoilControl.SmoothBoundary
