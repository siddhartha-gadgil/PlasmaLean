/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCriticalViscosity
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Descent to the boundary for viscosity eikonal solutions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology


open Fields Forms Contract
open scoped RealInnerProductSpace

variable {A : (ℝ × ℝ) → (ℝ × ℝ →L[ℝ] Space)} {F G : ℝ × ℝ → ℝ} {q : ℝ × ℝ}

private theorem smooth_norm_sub (a b : Space) {ε : ℝ} (ep : 0 < ε) :
    √(‖a‖^2 + ε) - √(‖b‖^2 + ε) ≤ ‖a-b‖ := by
  have bnd : ‖b‖ ≤ √(‖b‖^2 + ε) :=
    (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (by linarith)
  have norm : ‖a‖ ≤ ‖a-b‖ + ‖b‖ := by simpa using norm_add_le (a-b) b
  rw [sub_le_iff_le_add,Real.sqrt_le_iff]
  exact ⟨by positivity,by
    nlinarith [Real.sq_sqrt (show 0 ≤ ‖b‖^2 + ε by positivity),
      pow_le_pow_left₀ (norm_nonneg _) norm 2,
      mul_le_mul_of_nonneg_left bnd (norm_nonneg (a-b))]⟩

private theorem cone_test (L : ℝ × ℝ →L[ℝ] Space) {δ ε : ℝ} (dp : 0 ≤ δ) (ep : 0 < ε)
    (c : ℝ) (z : ℝ × ℝ) :
    let J := fun x => c - δ*√(‖L (q-x)‖^2 + ε)
    DifferentiableAt ℝ J z ∧ ∀ v, fderiv ℝ J z v ≤ δ*‖L v‖ := by
  intro J
  have d : DifferentiableAt ℝ (fun x => L (q-x)) z := by fun_prop
  have dj : DifferentiableAt ℝ J z :=
    differentiableAt_const c |>.sub ((((d.norm_sq (𝕜 := ℝ)).add_const ε).sqrt (by positivity)).const_mul δ)
  refine ⟨dj,?_⟩
  have h : Dominated (fun _ => δ • L) J := by
    intro x y M b
    have a := b x (left_mem_segment ℝ x y)
    rw [smul_apply,norm_smul,Real.norm_of_nonneg dp] at a
    have l := mul_le_mul_of_nonneg_left (smooth_norm_sub (L (q-x)) (L (q-y)) ep) dp
    rw [← map_sub,sub_sub_sub_cancel_left] at l
    unfold J
    linarith
  intro v
  simpa [smul_apply,norm_smul,Real.norm_of_nonneg dp] using
    h.derivative_le continuous_const dj v

theorem cone_descent {δ r : ℝ} (sol : ViscosityEikonal A F) (rp : 0 < r)
    (dp : 0 ≤ δ) (strict : ∀ z ∈ Metric.closedBall q r, ∀ v : ℝ × ℝ, v ≠ 0 →
      δ*‖A q v‖ < ‖A z v‖) :
    ∃ y ∈ Metric.sphere q r, δ*‖A q (q-y)‖ ≤ F q - F y := by
  by_contra! fail
  let K := fun y => F y + δ*‖A q (q-y)‖
  have cf := sol.1
  have ck : Continuous K := by unfold K; fun_prop
  obtain ⟨y,hy,low⟩ := (isCompact_sphere q r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr rp.le) ck.continuousOn
  have gap : F q < K y := by unfold K; linarith [fail y hy]
  have small : ∀ᶠ ε : ℝ in 𝓝[>] 0, F q + δ*√ε < K y := by
    have c : Continuous (fun ε : ℝ => F q + δ*√ε) := by fun_prop
    exact (c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simpa using gap : F q + δ*√(0:ℝ) < K y))
  obtain ⟨ε,b,ep⟩ := (small.and (eventually_mem_nhdsWithin)).exists
  change 0 < ε at ep
  let D := fun x => δ*√(‖A q (q-x)‖^2 + ε)
  have cd : Continuous D := by unfold D; fun_prop
  obtain ⟨z,hz,minz⟩ := (isCompact_closedBall q r).exists_isMinOn
    ⟨q,Metric.mem_closedBall_self rp.le⟩ (cf.add cd).continuousOn
  have inner : z ∈ Metric.ball q r := by
    apply Metric.mem_ball.mpr
    refine (Metric.mem_closedBall.mp hz).lt_of_ne ?_
    intro e
    have a : K y ≤ K z := low (Metric.mem_sphere.mpr e)
    have p : K z ≤ F z + D z := by
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_left _ dp
      exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (by linarith)
    have s : F z + D z ≤ F q + D q := minz (Metric.mem_closedBall_self rp.le)
    exact b.not_ge (by simpa [D] using a.trans (p.trans s))
  let J := fun x => F z + D z - D x
  obtain ⟨dj,le⟩ := cone_test (q := q) (A q) dp ep (F z + D z) z
  have touch : J z = F z := by simp [J]
  have below : ∀ᶠ x in 𝓝 z, J x ≤ F x := by
    filter_upwards [Metric.isOpen_ball.mem_nhds inner] with x hx
    exact sub_le_iff_le_add.mpr (minz (Metric.ball_subset_closedBall hx))
  obtain ⟨v,nz,lo⟩ := (sol.2 z J dj touch).2 below
  exact (strict z hz v nz).not_ge (lo.trans (le v))

end PlasmaLean.Circular.Construction.Flow
