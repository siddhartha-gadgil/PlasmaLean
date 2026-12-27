/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistDynamics

/-! # Angular distortion and the analytic inverse of an invariant graph -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields Real Axis

open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation

variable {τ s r : ℝ} {E : Plane → Plane}

theorem distortion (g : InvariantGraph τ s r E) (t Ω : ℝ) :
    |g.H (t+Ω) - g.H t - Ω| ≤ π := by
  let D := fun u => g.H u - u
  have per : Function.Periodic D (2*π) := by
    intro u
    simp only [D,g.degree,add_sub_add_right_eq_sub]
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos Ω 0
  rw [zero_add] at hk
  have e : g.H (t+Ω) - g.H t - Ω = D (t+Ω) - D t := by unfold D; ring
  rw [e,← per.sub_zsmul_eq k (x := t+Ω)]
  refine (g.bounds.2.1 _ _).trans ?_
  rw [show t + Ω - k • (2 * π) - t = Ω - k • (2 * π) by ring,abs_of_nonneg hk.1]
  linarith [hk.2]

theorem analytic_lift (g : InvariantGraph τ s r E) (an : AnalyticOnNhd ℝ g.X univ) :
    AnalyticOnNhd ℝ (fun x => g.H.symm x) univ := by
  intro x _
  obtain ⟨u,rfl⟩ := g.H.surjective x
  have a : AnalyticAt ℝ g.H u := analyticAt_fst.comp (an u trivial)
  let d := deriv g.H u
  have nz : d ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (g.slope u).1)
  let L := ContinuousLinearMap.toSpanSingleton ℝ d
  let M := ContinuousLinearMap.toSpanSingleton ℝ d⁻¹
  have left : Function.LeftInverse M L := by
    intro z
    change z * d * d⁻¹ = z
    exact mul_inv_cancel_right₀ nz z
  have right : Function.RightInverse M L := by
    intro z
    change z * d⁻¹ * d = z
    exact inv_mul_cancel_right₀ nz z
  let i := ContinuousLinearEquiv.ofContinuousLinearMap L M
    (ContinuousLinearMap.ext right) (ContinuousLinearMap.ext left)
  have eq : fderiv ℝ g.H u = i.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_ring
    rw [fderiv_apply_one_eq_deriv]
    exact (one_mul d).symm
  exact g.H.toOpenPartialHomeomorph.analyticAt_symm' (i := i) (a := u) (mem_univ _) a eq

end PlasmaLean.Circular.Construction.Flow.Persist
