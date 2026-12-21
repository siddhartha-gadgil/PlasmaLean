/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.Maxwell

/-! # Radial regularization of the filament field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Fields WithLp ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

def wireKernel (f : ℝ → ℝ) (x : Space) : Space := f (‖x‖^2) • x

variable {f : ℝ → ℝ}

theorem wireKernel_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (wireKernel f) := by
  unfold wireKernel
  exact (hf.comp (contDiff_id.norm_sq ℝ)).smul contDiff_id

theorem fderiv_wireKernel_apply (hf : ContDiff ℝ ∞ f) (r v : Space) :
    fderiv ℝ (wireKernel f) r v =
      f (‖r‖^2) • v + (deriv f (‖r‖^2) * (2 * ⟪r, v⟫)) • r := by
  have d := ((hf.differentiable (by simp) (‖r‖^2)).hasDerivAt.comp_hasFDerivAt r
    (hasStrictFDerivAt_norm_sq r).hasFDerivAt).smul (hasFDerivAt_id r)
  rw [show fderiv ℝ (wireKernel f) r = _ from d.fderiv]
  simp [nsmul_eq_mul]

theorem divergence_cross_wire (hf : ContDiff ℝ ∞ f) (a r : Space) :
    divergence ((crossBilinear a).comp (fderiv ℝ (wireKernel f) r)) = 0 := by
  rw [divergence_apply]
  simp only [ContinuousLinearMap.comp_apply, crossBilinear_apply, fderiv_wireKernel_apply hf r,
    EuclideanSpace.inner_single_right]
  simp only [(cross_coords _ _).1, (cross_coords _ _).2.1, (cross_coords _ _).2.2]
  simp
  ring

theorem curl_cross_wire (hf : ContDiff ℝ ∞ f) (a r : Space) :
    curl ((crossBilinear a).comp (fderiv ℝ (wireKernel f) r)) =
      (3*f (‖r‖^2) + 2*‖r‖^2*deriv f (‖r‖^2)) • a - (fderiv ℝ (wireKernel f) r a) := by
  have hsq := EuclideanSpace.real_norm_sq_eq r
  rw [Fin.sum_univ_three] at hsq
  obtain ⟨h0, h1, h2⟩ := curl_coords ((crossBilinear a).comp (fderiv ℝ (wireKernel f) r))
  have hin : ⟪r, a⟫ = r 0 * a 0 + r 1 * a 1 + r 2 * a 2 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
  refine space_ext ?_ ?_ ?_
  · simp only [h0, ContinuousLinearMap.comp_apply, crossBilinear_apply,
      fderiv_wireKernel_apply hf r, EuclideanSpace.inner_single_right,
      (cross_coords _ _).2.1, (cross_coords _ _).2.2, hin]
    simp [hsq]
    ring
  · simp only [h1, ContinuousLinearMap.comp_apply, crossBilinear_apply,
      fderiv_wireKernel_apply hf r, EuclideanSpace.inner_single_right, (cross_coords _ _).1,
      (cross_coords _ _).2.2, hin]
    simp [hsq]
    ring
  · simp only [h2, ContinuousLinearMap.comp_apply, crossBilinear_apply,
      fderiv_wireKernel_apply hf r, EuclideanSpace.inner_single_right, (cross_coords _ _).1,
      (cross_coords _ _).2.1, hin]
    simp [hsq]
    ring

end PlasmaLean.Circular.CoilControl
