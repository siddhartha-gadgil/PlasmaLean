/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMeridianPeriods

/-! # Changing the middle longitude without changing the enclosed current -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Real Fields Forms

def longitudeControl (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  ContinuousLinearMap.snd ℝ ℝ ℝ + fderiv ℝ v p

theorem longitude_direction (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (ω : ℝ) :
    longitudeControl v p (ω,1) = 1 + fderiv ℝ v p (ω,1) := rfl

variable {v : ℝ × ℝ → ℝ} {B B' : Space → Space} {R z : ℝ → ℝ → ℝ}

private theorem shifted_integral
    (cv : ContDiff ℝ 1 v) (a : ℝ)
    {c : ℝ → ℝ × ℝ} {w : ℝ × ℝ} (dc : ∀ t, HasDerivAt c w t)
    (period : v (c (2*π)) = v (c 0))
    {A : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ} (ca : Continuous A) :
    (∫ t in (0:ℝ)..2*π, (A (c t) + a • longitudeControl v (c t)) w) =
      (∫ t in (0:ℝ)..2*π, A (c t) w) + a * (2*π*w.2) := by
  have cc := continuous_iff_continuousAt.mpr (fun t => (dc t).continuousAt)
  have f : Continuous (fun t => A (c t) w) := (ca.comp cc).clm_apply continuous_const
  have g : Continuous (fun t => fderiv ℝ v (c t) w) :=
    ((cv.continuous_fderiv one_ne_zero).comp cc).clm_apply continuous_const
  have d (t) : HasDerivAt (v ∘ c) (fderiv ℝ v (c t) w) t :=
    ((cv.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t (dc t)
  have e : (∫ t in (0:ℝ)..2*π, fderiv ℝ v (c t) w) = 0 :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
      (g.intervalIntegrable _ _)).trans (sub_eq_zero.mpr period)
  change (∫ t in (0:ℝ)..2*π, A (c t) w + a * (w.2 + fderiv ℝ v (c t) w)) = _
  have h : Continuous (fun t => a * (w.2 + fderiv ℝ v (c t) w)) :=
    continuous_const.mul ((continuous_const (y := w.2)).add g)
  rw [intervalIntegral.integral_add (f.intervalIntegrable _ _)
    (h.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const (g.intervalIntegrable _ _),
    e,intervalIntegral.integral_const,sub_zero,smul_eq_mul,add_zero]

/-- The same scalar can be applied at both faces, with a separate exact correction on each. -/
theorem longitude_periods (tor : PeriodicC2Torus R z)
    (cb : ∀ p, ContinuousAt B (torusMap R z p))
    (cv : ContDiff ℝ 1 v) (pa : ∀ x y, v (x+2*π,y) = v (x,y))
    (pu : ∀ x y, v (x,y+2*π) = v (x,y)) (a θ φ : ℝ) :
    (∫ t in (0:ℝ)..2*π, (torusForm B R z (t,φ) + a • longitudeControl v (t,φ)) (1,0)) =
      poloidalPeriod B R z φ ∧
    (∫ t in (0:ℝ)..2*π, (torusForm B R z (θ,t) + a • longitudeControl v (θ,t)) (0,1)) =
      toroidalPeriod B R z θ + a * (2*π) := by
  have ca := tor.continuous_torusForm cb
  constructor
  · have d (t) : HasDerivAt (fun s : ℝ => (s,φ)) (1,0) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t φ)
    simpa [poloidalPeriod] using shifted_integral cv a d (by simpa using pa 0 φ) ca
  · have d (t) : HasDerivAt (fun s : ℝ => (θ,s)) (0,1) t :=
      (hasDerivAt_const t θ).prodMk (hasDerivAt_id' t)
    simpa [toroidalPeriod] using shifted_integral cv a d (by simpa using pu θ 0) ca

theorem longitude_change (tor : PeriodicC2Torus R z)
    (cb : ∀ p, ContinuousAt B (torusMap R z p))
    (cv : ContDiff ℝ 1 v) (pa : ∀ x y, v (x+2*π,y) = v (x,y))
    (pu : ∀ x y, v (x,y+2*π) = v (x,y)) (a : ℝ)
    (change : ∀ p, torusForm B' R z p = torusForm B R z p + a • longitudeControl v p)
    (θ φ : ℝ) :
    poloidalPeriod B' R z φ = poloidalPeriod B R z φ ∧
    toroidalPeriod B' R z θ = toroidalPeriod B R z θ + a * (2*π) := by
  simpa only [poloidalPeriod,toroidalPeriod,change] using longitude_periods tor cb cv pa pu a θ φ

end PlasmaLean.Circular.CoilControl
