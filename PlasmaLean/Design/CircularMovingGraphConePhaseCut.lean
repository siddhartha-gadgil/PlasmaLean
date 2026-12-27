/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphConePhaseVariation

/-! # Weighted phase inequalities and the planar comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Cone
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

theorem beta_smooth : ContDiff ℝ ∞ beta :=
  (((contDiff_const.add (contDiff_id.norm_sq ℝ)).sqrt
    (fun x => show 1+‖x‖^2 ≠ (0:ℝ) by positivity)).neg).exp

theorem beta_slope (x : Tangent) : ‖fderiv ℝ beta x‖ ≤ beta x := by
  have h := ((((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq.const_add 1).sqrt
    (by dsimp; positivity)).neg).exp
  simp only [Pi.neg_apply,id_eq] at h
  unfold beta
  rw [h.fderiv,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _),norm_neg]
  apply mul_le_of_le_one_right (exp_pos _).le
  simp only [ContinuousLinearMap.comp_id,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ 1/(2*√(1+‖x‖^2)) by positivity)]
  rw [one_div,inv_mul_le_iff₀ (by positivity),mul_one,two_smul]
  have hx : ‖x‖ ≤ √(1+‖x‖^2) := le_sqrt_of_sq_le (by linarith)
  exact (norm_add_le _ _).trans (by rw [innerSL_apply_norm]; linarith)

/-- Tangent test functions with the global speed bound for the flux. -/
def TangentTest (η : Tangent → ℝ) : Prop :=
  ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ ∀ x,
    0 ≤ η x ∧ η x ≤ beta x ∧ ‖fderiv ℝ η x‖ ≤ 2 * beta x

private theorem shrink {ψ : Tangent → ℝ} (c : ContDiff ℝ ∞ ψ) {M r : ℝ}
    (hM : ∀ x, ‖fderiv ℝ ψ x‖ ≤ M) (pr : 0 < r) (hr : M*r ≤ 1) (x : Tangent) :
    ‖fderiv ℝ (ψ ∘ (r • (id : Tangent → Tangent))) x‖ ≤ 1 := by
  have d := (c.differentiable (by simp) ((r • (id : Tangent → Tangent)) x)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul r)
  rw [d.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [norm_smul,ContinuousLinearMap.norm_id,mul_one,Real.norm_eq_abs,abs_of_pos pr]
  exact (mul_le_mul_of_nonneg_right (hM _) pr.le).trans hr

theorem compact_tests :
    ∃ η : ℕ → Tangent → ℝ, (∀ n, TangentTest (η n)) ∧
      ∀ x, Tendsto (fun n => η n x) atTop (𝓝 (beta x)) := by
  let ψ : ContDiffBump (0 : Tangent) := ⟨1,2,by norm_num,by norm_num⟩
  have c : ContDiff ℝ ∞ ψ := ψ.contDiff
  obtain ⟨M,hM⟩ := (ψ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (c.continuous_fderiv (by simp))
  have m := (norm_nonneg _).trans (hM 0)
  let a (n : ℕ) := (M+1+(n:ℝ))⁻¹
  have p (n) : 0 < a n := by unfold a; positivity
  let w (n : ℕ) := ⇑ψ ∘ (a n • (id : Tangent → Tangent))
  have smooth (n) : ContDiff ℝ ∞ (w n) := c.comp (show ContDiff ℝ ∞ (fun x : Tangent => a n • x) by fun_prop)
  refine ⟨fun n => beta * w n,fun n => ⟨beta_smooth.mul (smooth n),
    (ψ.hasCompactSupport.comp_smul (p n).ne').mul_left,?_⟩,?_⟩
  · intro x
    have pos : 0 ≤ beta x := (exp_pos _).le
    refine ⟨mul_nonneg pos ψ.nonneg,mul_le_of_le_one_right pos ψ.le_one,?_⟩
    have u : ‖fderiv ℝ (w n) x‖ ≤ 1 := by
      exact shrink c hM (p n) ((mul_inv_le_iff₀
        (by positivity : 0 < M+1+(n:ℝ))).mpr (by linarith)) x
    rw [((beta_smooth.differentiable (by simp) x).hasFDerivAt.mul
      ((smooth n).differentiable (by simp) x).hasFDerivAt).fderiv]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg pos,
      abs_of_nonneg (show 0 ≤ w n x from ψ.nonneg),two_mul]
    exact add_le_add (mul_le_of_le_one_right pos u)
      ((mul_le_of_le_one_left (norm_nonneg _) ψ.le_one).trans (beta_slope x))
  intro x
  have lim : Tendsto a atTop (𝓝 0) :=
    (tendsto_atTop_add_const_left atTop (M+1) tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have l := (ψ.continuous.tendsto 0).comp
    (show Tendsto (fun n => a n • x) atTop (𝓝 0) by simpa using lim.smul_const x)
  have z : ψ 0 = 1 := ψ.one_of_mem_closedBall (Metric.mem_closedBall_self ψ.rIn_pos.le)
  simpa only [z,mul_one,Pi.mul_apply,w,Function.comp_apply,Pi.smul_apply,id_eq] using l.const_mul (beta x)

end PlasmaLean.Circular.Construction.Flow.Persist.Cone
