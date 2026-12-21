/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularLiftData
public import PlasmaLean.Design.CircularNewtonDomain


/-! # Restriction of complex angular derivatives to real labels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
def slice (f : Angular) : Label := fun z => (f (z.1,z.2)).re

private def embed : (ℝ × ℝ) →L[ℝ] Angles :=
  (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
    (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))

theorem slice_smooth {s : ℝ} {f : Angular} (hs : 0 < s)
    (h : ∀ z ∈ strip s, ContDiffAt ℂ 2 f z) : ContDiff ℝ 1 (slice f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  have d := (h (embed z) (by simp [embed,strip,hs])).restrict_scalars ℝ
  exact Complex.reCLM.contDiff.contDiffAt.comp z
    ((d.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp z embed.contDiff.contDiffAt)

theorem slice_deriv {s : ℝ} {f : Angular} (hs : 0 < s)
    (h : ∀ z ∈ strip s, ContDiffAt ℂ 2 f z) (z v : ℝ × ℝ) :
    fderiv ℝ (slice f) z v = (fderiv ℂ f (z.1,z.2) (v.1,v.2)).re := by
  have d := (h (embed z) (by simp [embed,strip,hs])).differentiableAt (by norm_num)
  have e := Complex.reCLM.hasFDerivAt.comp z
    ((d.hasFDerivAt.restrictScalars ℝ).comp z embed.hasFDerivAt)
  change fderiv ℝ (Complex.reCLM ∘ f ∘ embed) z v = _
  rw [e.fderiv]
  rfl

theorem axes_bound {D : (ℝ × ℝ) →L[ℝ] ℝ} {δ : ℝ}
    (a : ‖D (1,0)‖ ≤ δ) (u : ‖D (0,1)‖ ≤ δ) : ‖D‖ ≤ 2*δ := by
  have nn := (norm_nonneg _).trans a
  apply D.opNorm_le_bound (by positivity)
  intro v
  have eq : D v = v.1 • D (1,0) + v.2 • D (0,1) := by
    rw [← map_smul,← map_smul,← map_add]
    simp
  rw [eq]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Prod.norm_def]
  have b := mul_le_mul (le_max_left ‖v.1‖ ‖v.2‖) a (norm_nonneg _) (by positivity)
  have c := mul_le_mul (le_max_right ‖v.1‖ ‖v.2‖) u (norm_nonneg _) (by positivity)
  linarith

theorem slice_deriv_bound {s δ : ℝ} {f g : Angular} (hs : 0 < s)
    (hf : ∀ z ∈ strip s, ContDiffAt ℂ 2 f z)
    (hg : ∀ z ∈ strip s, ContDiffAt ℂ 2 g z) (z : ℝ × ℝ)
    (a : ‖fderiv ℂ f (z.1,z.2) (1,0) - fderiv ℂ g (z.1,z.2) (1,0)‖ ≤ δ)
    (u : ‖fderiv ℂ f (z.1,z.2) (0,1) - fderiv ℂ g (z.1,z.2) (0,1)‖ ≤ δ) :
    ‖fderiv ℝ (slice f) z - fderiv ℝ (slice g) z‖ ≤ 2*δ := by
  apply axes_bound <;>
    simp only [sub_apply,slice_deriv hs hf,slice_deriv hs hg,
      Complex.ofReal_one,Complex.ofReal_zero,← Complex.sub_re,Real.norm_eq_abs]
  · exact (Complex.abs_re_le_norm _).trans a
  · exact (Complex.abs_re_le_norm _).trans u

end PlasmaLean.Circular.CoilControl.Newton
