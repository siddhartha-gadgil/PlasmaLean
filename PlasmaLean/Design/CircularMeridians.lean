/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularAxis
public import PlasmaLean.Theory.Circular.Filaments
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Geometric bounds for round meridians surrounding the unit circle -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Coil
open Axis Fields Vacuum Real

/-- A family of meridians on the circular torus of minor radius r. -/
def meridian (r u t : ℝ) : Space :=
  (1+r*cos (2*π*t)) • circle (2*π*u) + (r*sin (2*π*t)) • coordVec 2

/-- The tangent to a meridian, in turns per unit parameter. -/
theorem deriv_meridian (r u t : ℝ) :
    deriv (meridian r u) t =
      (-(2*π*r)*sin (2*π*t)) • circle (2*π*u) +
      (2*π*r*cos (2*π*t)) • coordVec 2 := by
  have hd := (hasDerivAt_id' t).const_mul (2*π)
  have he := ((((hd.cos.const_mul r).const_add 1).smul_const (circle (2*π*u))).fun_add
    ((hd.sin.const_mul r).smul_const (coordVec 2))).deriv
  unfold meridian
  convert he using 1
  ring_nf

private theorem norm_sq (a b t : ℝ) :
    ‖a • circle t + b • coordVec 2‖^2 = a^2+b^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, circle, coordVec]
  linear_combination a^2 * cos_sq_add_sin_sq t

/-- Every point on each wire is at least the minor radius away from the axis. -/
theorem axis_clearance {r : ℝ} (hr : r < 1) (hp : 0 < r) (u t θ : ℝ) :
    r ≤ ‖circle θ - meridian r u t‖ := by
  have h : ‖circle θ - meridian r u t‖^2 = r^2 +
      2*(1+r*cos (2*π*t))*(1-cos (θ-2*π*u)) := by
    rw [EuclideanSpace.norm_sq_eq, cos_sub]
    simp [Fin.sum_univ_three, circle, coordVec, meridian]
    linear_combination cos_sq_add_sin_sq θ +
      (1+r*cos (2*π*t))^2 * cos_sq_add_sin_sq (2*π*u) +
      r^2 * cos_sq_add_sin_sq (2*π*t)
  have ha : 0 ≤ 1+r*cos (2*π*t) := by
    nlinarith [neg_one_le_cos (2*π*t)]
  have hb : 0 ≤ 1-cos (θ-2*π*u) := sub_nonneg.mpr (cos_le_one _)
  nlinarith [norm_nonneg (circle θ - meridian r u t), mul_nonneg ha hb]

private theorem circle_lip (u v : ℝ) :
    ‖circle (2*π*u) - circle (2*π*v)‖ ≤ 2*π*dist u v := by
  have h (t : ℝ) : ‖deriv circle t‖ ≤ 1 := by
    rw [(circle_deriv t).deriv]
    have e : ‖tangent t‖^2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three, tangent, coordVec, sin_sq_add_cos_sq]
    nlinarith
  have e := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (circle_deriv t).differentiableAt) (fun t _ => h t)
    (Set.mem_univ (2*π*v)) (Set.mem_univ (2*π*u))
  rw [one_mul, ← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2*π),
    ← dist_eq_norm] at e
  exact e

private theorem meridian_speed {r : ℝ} (hp : 0 < r) (u t : ℝ) :
    ‖deriv (meridian r u) t‖ = 2*π*r := by
  rw [deriv_meridian]
  have he := norm_sq (-(2*π*r)*sin (2*π*t)) (2*π*r*cos (2*π*t)) (2*π*u)
  rw [mul_pow, mul_pow (2*π*r), neg_sq, ← mul_add, sin_sq_add_cos_sq, mul_one] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp he

private theorem lip {a A : ℝ} (ha : |a| ≤ A) (u v : ℝ) (w : Space) :
    ‖a • circle (2*π*u) + w - (a • circle (2*π*v) + w)‖ ≤ A*(2*π)*dist u v := by
  rw [add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc A]
  exact mul_le_mul ha (circle_lip u v) (norm_nonneg _) ((abs_nonneg _).trans ha)

/-- A concrete layer for the filament quadrature theorem. The bound concerns
the observation circle only and does not assert a fit to any given target. -/
def roundLayer (r : ℝ) (hp : 0 < r) (hr : r < 1) : Layer (Set.range circle) where
  curve := meridian r
  d := r/2
  V := 2*π*r
  P := (1+r)*(2*π)
  T := (2*π*r)*(2*π)
  hd := by positivity
  hv := by positivity
  hp := by positivity
  ht := by positivity
  smooth := by intro u; unfold meridian; fun_prop
  closed := by intro u; simp [meridian]
  sep := by
    rintro _ ⟨θ,rfl⟩ u t _
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact axis_clearance hr hp u t θ
  speed := by
    intro u t _
    exact (meridian_speed hp u t).le
  pos := by
    intro u v t _
    apply lip
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_mul, abs_of_pos hp]
    exact add_le_add_right (mul_le_of_le_one_right hp.le (abs_cos_le_one _)) _
  tan := by
    intro u v t _
    rw [deriv_meridian, deriv_meridian]
    apply lip
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2*π*r)]
    exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)
  integrable := by
    rintro _ ⟨θ,rfl⟩ u
    apply ContinuousOn.intervalIntegrable
    apply filamentKernel_continuousOn
    · unfold meridian; fun_prop
    · have he : deriv (meridian r u) = _ := funext (deriv_meridian r u)
      rw [he]; fun_prop
    · intro t _
      exact norm_pos_iff.mp (hp.trans_le (axis_clearance hr hp u t θ))


/-- The clearance estimate is attained at the axis point of matching azimuth. -/
theorem exact_clearance {r : ℝ} (hp : 0 < r) (u t : ℝ) :
    ‖circle (2*π*u) - meridian r u t‖ = r := by
  have h : meridian r u t - circle (2*π*u) =
      (r*cos (2*π*t)) • circle (2*π*u) + (r*sin (2*π*t)) • coordVec 2 := by
    rw [meridian, add_smul, one_smul, add_assoc, add_sub_cancel_left]
  rw [norm_sub_rev, h]
  apply (sq_eq_sq₀ (norm_nonneg _) hp.le).mp
  rw [norm_sq, mul_pow, mul_pow r, ← mul_add, cos_sq_add_sin_sq, mul_one]

/-- Different radii give different winding surfaces with this minimum spacing. -/
theorem layer_spacing {r s : ℝ} (hp : 0 < r) (hrs : r < s) (hs : s < 1)
    (u t v w : ℝ) :
    s-r ≤ ‖meridian r u t - meridian s v w‖ := by
  have h := (axis_clearance hs (hp.trans hrs) v w (2*π*u)).trans
    (norm_sub_le_norm_sub_add_norm_sub _ (meridian r u t) _)
  rw [exact_clearance hp] at h
  linarith

end PlasmaLean.Circular.Coil
