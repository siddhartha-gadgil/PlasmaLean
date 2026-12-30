/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewGaussianProfile

/-! # Normal Gaussian Frequency.profile energy and derivative at the face -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace HalfAudit.Gaussian
open Metric
open scoped ENNReal NNReal

theorem gauss_deriv (x : ℝ) : deriv gauss x = gauss x * (-(2*x)) := by
  have h : HasDerivAt gauss (gauss x * (-(2*x))) x := by
    unfold gauss
    simpa using ((hasDerivAt_id' x).pow 2).neg.exp
  exact h.deriv

def volumeCost (g : ℝ → ℝ) (r t : ℝ) := (deriv g t)^2 + r^2 * (g t)^2

theorem gauss_int {r : ℝ} (p : 0 < r) :
    Integrable (volumeCost (Frequency.profile gauss r) r) := by
  have c : ContDiff ℝ ∞ (Frequency.profile gauss r) :=
    gauss_smooth.comp (contDiff_const.mul contDiff_id)
  have e := (integrable_exp_neg_mul_sq (sq_pos_of_pos p)).const_mul (4*r^2)
  apply e.mono' (((c.continuous_deriv (by simp)).pow 2).add
    (continuous_const.mul (c.continuous.pow 2))).aestronglyMeasurable
  filter_upwards with t
  change ‖volumeCost (Frequency.profile gauss r) r t‖ ≤ 4*r^2 * exp (-(r^2)*t^2)
  rw [volumeCost,Real.norm_of_nonneg (by positivity),
    profile_deriv (gauss_smooth.differentiable (by simp)),gauss_deriv,Frequency.profile]
  rw [show -(r^2)*t^2 = -((r*t)^2) by ring]
  unfold gauss
  rw [exp_neg]
  field_simp
  nlinarith [Real.add_one_le_exp (r^2*t^2)]

variable {χ : ℝ → ℝ} {d : ℝ}

def window (χ : ℝ → ℝ) (r t : ℝ) := χ t * Frequency.profile gauss r t

theorem Cut.window_smooth (h : Cut χ d) (r : ℝ) : ContDiff ℝ ∞ (window χ r) :=
  h.regular.mul (gauss_smooth.comp (contDiff_const.mul contDiff_id))

theorem Cut.window_deriv (h : Cut χ d) (r t : ℝ) :
    deriv (window χ r) t = deriv χ t * Frequency.profile gauss r t + χ t * deriv (Frequency.profile gauss r) t :=
  deriv_fun_mul (h.regular.differentiable (by simp) _)
    ((gauss_smooth.comp (contDiff_const.mul contDiff_id)).differentiable (by simp) _)

theorem Cut.window_zero (h : Cut χ d) (r : ℝ) :
    window χ r 0 = 1 ∧ deriv (window χ r) 0 = 0 := by
  rw [h.window_deriv r,window,profile_deriv (gauss_smooth.differentiable (by simp)),
    gauss_deriv,h.center.deriv_eq,h.center.eq_of_nhds]
  simp [Frequency.profile,gauss]

theorem Cut.bound (h : Cut χ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |χ t| ≤ C ∧ |deriv χ t| ≤ C := by
  obtain ⟨a,h₁⟩ := h.compact.exists_bound_of_continuous h.regular.continuous
  obtain ⟨b,h₂⟩ := h.compact.deriv.exists_bound_of_continuous (h.regular.continuous_deriv (by simp))
  simp only [Real.norm_eq_abs] at h₁ h₂
  exact ⟨max a b, (abs_nonneg _).trans ((h₁ 0).trans (le_max_left _ _)),
    fun t => ⟨(h₁ _).trans (le_max_left _ _),(h₂ _).trans (le_max_right _ _)⟩⟩

end HalfAudit.Gaussian
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
