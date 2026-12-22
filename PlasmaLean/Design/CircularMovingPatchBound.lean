/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingPatchGlue

/-! # Uniform complex patches from real-centered disk estimates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric PhaseData Stress
open RotationSeries
open PlasmaLean.Circular.Construction.Flow.Cauchy

variable {S : Set Plane} {T : Plane → Plane} {ρ : Plane → ℝ}
  {P : Angles → Angles} {q : Angles → ℂ} {x : Plane} {r M : ℝ}

theorem patch_bounds (pr : 0 < r) (pm : 0 < M) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ {P : Angles → Angles} {q : Angles → ℂ} {x : Angles},
      AnalyticOnNhd ℂ P (ball x r) →
      (∀ z ∈ ball x r, ‖P z - P x‖ ≤ M) →
      AnalyticOnNhd ℂ q (ball x r) →
      (∀ z ∈ ball x r, ‖q z‖ ≤ M ∧ ‖(q z)⁻¹‖ ≤ M ∧ q z ≠ 0) →
      AnalyticOnNhd ℂ q (ball (P x) r) →
      (∀ᶠ z in 𝓝 x, (fderiv ℂ P z).det * q z = q (P z)) →
      ∀ z ∈ closedBall x a, RotationSeries.Patch P q z C := by
  let D := 2*M/(r/2)
  have pd : 0 < D := by unfold D; positivity
  let b := min (r/4) (r/D)
  have pb : 0 < b := by unfold b; positivity
  have br : b ≤ r/4 := min_le_left _ _
  have bd : D*b ≤ r := (le_div_iff₀' pd).mp (min_le_right _ _)
  let C := max M (max D (2*D/(r/4)))
  have m : M ≤ C := le_max_left _ _
  have d : D ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have e : 2*D/(r/4) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨b/2,C,half_pos pb,pm.trans_le m,?_⟩
  intro P q x ap bp aq bq aq' law
  have db (z) (hz : z ∈ ball x (r/2)) : ‖fderiv ℂ P z‖ ≤ D := by
    have est := ball_derivative (f := fun z => P z-P x) (half_pos pr)
      (fun u hu => (ap u hu).sub analyticAt_const) bp (ball_subset_ball (by linarith) hz)
    rwa [fderiv_sub_const] at est
  have hr : ball x (r/2) ⊆ ball x r := ball_subset_ball (by linarith)
  have bh : ball x b ⊆ ball x (r/2) := ball_subset_ball (by linarith)
  have sub : ball x b ⊆ ball x r := bh.trans hr
  have dr : AnalyticOnNhd ℂ (fderiv ℂ P) (ball x (r/2)) :=
    fun z hz => (ap z (hr hz)).fderiv
  have inside (z) (hz : z ∈ ball x b) : P z ∈ ball (P x) r := by
    have est := (convex_ball x (r/2)).norm_image_sub_le_of_norm_fderiv_le
      (fun t ht => (ap t (hr ht)).differentiableAt) db (mem_ball_self (half_pos pr)) (bh hz)
    rw [mem_ball,dist_eq_norm] at hz ⊢
    exact est.trans_lt ((mul_lt_mul_of_pos_left hz pd).trans_le bd)
  have id₁ : AnalyticOnNhd ℂ (fun z => (fderiv ℂ P z).det * q z) (ball x b) :=
    fun z hz => (det_analytic (ap z (sub hz))).mul (aq z (sub hz))
  have id₂ : AnalyticOnNhd ℂ (fun z => q (P z)) (ball x b) :=
    fun z hz => (aq' _ (inside z hz)).comp (ap z (sub hz))
  have eq := id₁.eqOn_of_preconnected_of_eventuallyEq id₂
    (convex_ball x b).isPreconnected (mem_ball_self pb) law
  intro z hz
  have hz' := closedBall_subset_ball (half_lt_self pb) hz
  obtain ⟨q₁,q₂,nz⟩ := bq z (sub hz')
  refine ⟨(ap z (sub hz')).differentiableAt,(dr z (bh hz')).differentiableAt,
    (aq z (sub hz')).differentiableAt,nz,(db z (bh hz')).trans d,?_,
    q₁.trans m,q₂.trans m,?_,eq hz'⟩
  · exact (ball_derivative (by positivity : 0 < r/4) dr db
      (ball_subset_ball (by linarith) hz')).trans e
  exact (ball_derivative (half_pos pr) aq (fun t ht => (bq t ht).1)
    (ball_subset_ball (by linarith) hz')).trans d

end Persist
end PlasmaLean.Circular.Construction.Flow
