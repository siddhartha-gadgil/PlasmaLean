/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularModeCohomology
public import Mathlib.Analysis.Complex.Liouville

/-! # Cauchy estimates on angular strips -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton

open Metric

theorem strip_add {s σ : ℝ} {z v : Angles} (hz : z ∈ strip (s-σ)) (hv : ‖v‖ ≤ σ) :
    z + v ∈ strip s := by
  have add {a b : ℂ} (ha : |a.im| < s-σ) (hb : ‖b‖ ≤ σ) : |(a+b).im| < s := by
    rw [Complex.add_im]
    exact (abs_add_le _ _).trans_lt (by linarith [(Complex.abs_im_le_norm _).trans hb])
  exact ⟨add hz.1 ((norm_fst_le _).trans hv), add hz.2 ((norm_snd_le _).trans hv)⟩

/-- A complex line in a unit direction stays inside the larger strip on
the closed disk of radius σ, so no dimension factor is needed. -/
theorem cauchy_strip {s σ A : ℝ} {f : Angles → ℂ} (ha : 0 ≤ A) (hs : 0 < σ)
    (h : StripFunction s A f) (z : Angles) (hz : z ∈ strip (s-σ)) :
    ‖fderiv ℂ f z‖ ≤ A/σ := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg ha hs.le)
  intro v hv
  let L (t : ℂ) := z + t • v
  have dL (t : ℂ) : HasDerivAt L v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add z
  have sub (t : ℂ) (ht : t ∈ closedBall (0:ℂ) σ) : L t ∈ strip s := by
    apply strip_add hz
    rw [norm_smul, hv, mul_one]
    simpa only [mem_closedBall, dist_zero_right] using ht
  have diff : DifferentiableOn ℂ (f ∘ L) (closedBall 0 σ) :=
    fun t ht => ((h.hol _ (sub t ht)).comp t (dL t).differentiableAt).differentiableWithinAt
  have eq := ((h.hol _ (sub 0 (mem_closedBall_self hs.le))).hasFDerivAt.comp_hasDerivAt
    0 (dL 0)).deriv
  rw [show L 0 = z by simp [L]] at eq
  rw [← eq]
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hs
    ⟨diff.mono ball_subset_closedBall, diff.continuousOn.mono closure_ball_subset_closedBall⟩
    (fun t ht => h.bound _ (sub t (sphere_subset_closedBall ht)))

end PlasmaLean.Circular.CoilControl.Newton
