/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAngleTestTaylor

/-! # Angular test convergence -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.AngleTest
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ContDiff RealInnerProductSpace

variable {f : Space → ℝ}

theorem smooth_fixed (i : Fin 3) (x : Space) : ContDiff ℝ ∞ (orbit i x) :=
  (orbit_smooth i).comp (show ContDiff ℝ ∞ (fun s : ℝ => (x,s)) by fun_prop)

def aux (f : Space → ℝ) (i : Fin 3) (x u : Space) (s : ℝ) :=
  fderiv ℝ f (orbit i x s) (deriv (orbit i u) s)

theorem aux_smooth (c : ContDiff ℝ 2 f) (i : Fin 3) :
    ContDiff ℝ 1 (fun p : (Space × Space) × ℝ => aux f i p.1.1 p.1.2 p.2) := by
  have h := joint_deriv (n := 1) ((orbit_smooth i).of_le (by simp))
  have j : ContDiff ℝ 1 (fderiv ℝ f) := c.fderiv_right (by norm_num)
  exact (j.comp (((orbit_smooth i).of_le (by simp)).comp
    (show ContDiff ℝ 1 (fun p : (Space × Space) × ℝ => (p.1.1,p.2)) by
      fun_prop))).clm_apply (h.comp
        (show ContDiff ℝ 1 (fun p : (Space × Space) × ℝ => (p.1.2,p.2)) by fun_prop))

theorem factor (c : ContDiff ℝ 2 f) (i : Fin 3) (x u : Space)
    (r : ℝ) (eq : x = r • u) (s : ℝ) :
    deriv (deriv (curve f i x)) s = r * deriv (aux f i x u) s := by
  have e : orbit i x = r • orbit i u := by
    funext b
    rw [eq]
    exact map_smul (turnLinear b (i,true)) r u
  have d : deriv (curve f i x) = r • aux f i x u := by
    funext b
    have h := (c.differentiable (by simp) (orbit i x b)).hasFDerivAt.comp_hasDerivAt b
      (((smooth_fixed i x).differentiable (by simp) b).hasDerivAt)
    unfold curve
    rw [h.deriv]
    have g : deriv (orbit i x) b = r • deriv (orbit i u) b := by
      rw [e,deriv_const_smul r ((smooth_fixed i u).differentiable (by simp) b)]
    rw [g,map_smul]
    rfl
  have k : ContDiff ℝ 1 (aux f i x u) := (aux_smooth c i).comp
    (show ContDiff ℝ 1 (fun b : ℝ => ((x,u),b)) by fun_prop)
  rw [d,deriv_const_smul r (k.differentiable (by simp) s),smul_eq_mul]

theorem linear_bound (c : ContDiff ℝ 2 f) (i : Fin 3) (P : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space, ‖x‖ ≤ P → ∀ s : ℝ, |s| ≤ 1 →
      |deriv (deriv (curve f i x)) s| ≤ C*‖x‖ := by
  have h : Continuous (fun p : (Space × Space) × ℝ =>
      deriv (aux f i p.1.1 p.1.2) p.2) := by
    let g (z : Space × Space) := aux f i z.1 z.2
    have l : ContDiff ℝ 1 (Function.uncurry g) := aux_smooth c i
    exact (joint_deriv (n := 0) l).continuous
  obtain ⟨C,b⟩ := (((isCompact_closedBall (0:Space) P).prod
    (isCompact_closedBall (0:Space) 1)).prod (isCompact_Icc (a := (-1:ℝ)) (b := 1))).exists_bound_of_continuousOn h.continuousOn
  refine ⟨max C 0,le_max_right _ _,fun x hx s hs => ?_⟩
  let u := ‖x‖⁻¹ • x
  have a : ‖u‖ ≤ 1 := by
    by_cases h : x = 0
    · simp [u,h]
    rw [show ‖u‖ = 1 from norm_smul_inv_norm (𝕜 := ℝ) h]
  have e : x = ‖x‖ • u := by
    by_cases h : x = 0
    · simp [h]
    exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr h) x).symm
  have z := b ((x,u),s) ⟨⟨mem_closedBall_zero_iff.mpr hx,mem_closedBall_zero_iff.mpr a⟩,abs_le.mp hs⟩
  rw [factor c i x u ‖x‖ e,abs_mul,abs_of_nonneg (norm_nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _).symm.le.trans
    (z.trans (le_max_left _ _))) (norm_nonneg _)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.AngleTest
