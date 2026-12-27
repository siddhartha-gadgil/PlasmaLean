/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphLateralPair

/-! # Lateral flux on a backward light cone -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Lateral
open Metric Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Cone

private theorem radial_subst (w t : ℝ) (g : ℝ → ℝ) :
    (∫ r in Ioi (0:ℝ), r * g (t - √(r^2+w^2))) =
      ∫ s in Iio (t-|w|), (t-s)*g s := by
  let f (r : ℝ) := t - √(r^2+w^2)
  let d (r : ℝ) := -(r/√(r^2+w^2))
  have diff (r : ℝ) (pr : r ∈ Ioi (0:ℝ)) : HasDerivWithinAt f (d r) (Ioi 0) r := by
    have p : 0 < r := pr
    have h := ((((hasDerivAt_id' r).pow 2).add_const (w^2)).sqrt
      (by dsimp; positivity)).const_sub t
    convert h.hasDerivWithinAt using 1
    unfold d
    simp only [Pi.pow_apply]
    push_cast
    ring
  have inj : InjOn f (Ioi 0) := by
    intro a pa b pb eq
    change 0 < a at pa
    change 0 < b at pb
    unfold f at eq
    have m : √(a^2+w^2) = √(b^2+w^2) := by linarith
    have n := congrArg (fun x : ℝ => x^2) m
    rw [sq_sqrt (by positivity),sq_sqrt (by positivity)] at n
    nlinarith
  have image : f '' Ioi 0 = Iio (t-|w|) := by
    ext s
    constructor
    · rintro ⟨r,pr,rfl⟩
      change 0 < r at pr
      exact sub_lt_sub_left (show |w| < √(r^2+w^2) from
        (Real.lt_sqrt (abs_nonneg _)).mpr (by rw [sq_abs]; nlinarith)) _
    intro h
    have p : |w| < t-s := by change s < t-|w| at h; linarith
    have a := (abs_nonneg w).trans_lt p
    have b : 0 < (t-s)^2-w^2 := by rw [← sq_abs w]; exact sub_pos.mpr (pow_lt_pow_left₀ p (abs_nonneg _) (by norm_num))
    refine ⟨√((t-s)^2-w^2),Real.sqrt_pos.mpr b,?_⟩
    unfold f
    rw [sq_sqrt b.le,sub_add_cancel,Real.sqrt_sq a.le,sub_sub_cancel]
  rw [← image,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi diff inj]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change 0 < r at hr
  dsimp only [d,f,smul_eq_mul]
  rw [abs_neg,abs_of_pos (by positivity),sub_sub_cancel,← mul_assoc,
    div_mul_cancel₀ _ (by positivity)]

theorem polar (w t : ℝ) (g : ℝ → ℝ) :
    (∫ y : Tangent, if √(‖y‖^2+w^2) < t then g (t - √(‖y‖^2+w^2)) else 0) =
      2*π*∫ s in Ioo 0 (t-|w|), (t-s)*g s := by
  let a := (Ioi (0:ℝ)).indicator g
  have eq (y : Tangent) :
      (if √(‖y‖^2+w^2) < t then g (t - √(‖y‖^2+w^2)) else 0) =
        a (t - √(‖y‖^2+w^2)) := by simp [a,indicator,sub_pos]
  have vol : volume.real (ball (0:Tangent) 1) = π := by
    rw [Measure.real,EuclideanSpace.volume_ball_fin_two]
    simp [Real.pi_pos.le]
  simp_rw [eq]
  rw [integral_fun_norm_addHaar (volume : Measure Tangent) (fun r => a (t-√(r^2+w^2))),vol]
  simp only [Tangent,finrank_euclideanSpace_fin,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat]
  norm_num
  rw [radial_subst]
  unfold a
  simp_rw [← indicator_mul_right]
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
  rw [show Ioi (0:ℝ) ∩ Iio (t-|w|) = Ioo 0 (t-|w|) from rfl]
  ring

end PlasmaLean.Circular.Construction.Flow.Persist.Lateral
