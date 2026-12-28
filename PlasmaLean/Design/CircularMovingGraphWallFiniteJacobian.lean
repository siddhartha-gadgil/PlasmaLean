/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteRemainder

/-! # Jacobian bounds with constants independent of the displacement -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

variable {B V U : Space → Space} {x : Space} {D : Set Space}
variable {p γ h K : ℝ}

private theorem det_growth :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ A : Space →L[ℝ] Space, |A.det| ≤ L*‖A‖^3 := by
  obtain ⟨L,t⟩ := (isCompact_closedBall (0 : Space →L[ℝ] Space) 1).exists_bound_of_continuousOn
    material_det.continuous.continuousOn
  refine ⟨|L|,abs_nonneg _,fun A => ?_⟩
  by_cases j : A = 0
  · subst A
    have z : (0 : Space →L[ℝ] Space).det = 0 := by
      change LinearMap.det (0 : Space →ₗ[ℝ] Space) = 0
      simp [Space]
    simp [z]
  have p := norm_pos_iff.mpr j
  let B := ‖A‖⁻¹ • A
  have b : B ∈ closedBall (0 : Space →L[ℝ] Space) 1 := by
    simp [B,mem_closedBall,norm_smul,p.ne']
  have h : |B.det| ≤ |L| := by simpa using (t B b).trans (le_abs_self _)
  have d : A.det = ‖A‖^3 * B.det := by
    calc
      _ = (‖A‖ • B).det := by rw [show ‖A‖ • B = A from smul_inv_smul₀ p.ne' A]
      _ = ‖A‖^3 * B.det := by
        have y := LinearMap.det_smul ‖A‖ B.toLinearMap
        rw [show Module.finrank ℝ Space = 3 by simp [Space]] at y
        exact y
  rw [d,abs_mul,abs_of_pos (pow_pos p 3),mul_comm]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem distortion :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {V : Space → Space} {x : Space} {h : ℝ}, h ≤ 1 →
      ‖fderiv ℝ V x‖ ≤ h → |fieldDiv V x| ≤ L*h ∧ |(fderiv ℝ V x).det| ≤ L*h^3 ∧
      |pathJac V 1 x - 1 - fieldDiv V x| ≤ L*h^2 ∧ |pathJac V 1 x - 1| ≤ L*h := by
  obtain ⟨M,pm,k⟩ := det_growth
  let C := ‖divergenceCLM‖
  have pc : 0 ≤ C := norm_nonneg divergenceCLM
  let T := (C^2+C)/2+M
  have pt : 0 ≤ T := by unfold T; positivity
  refine ⟨C+T,add_nonneg pc pt,?_⟩
  intro V x h l u
  have p := (norm_nonneg _).trans u
  have a : |fieldDiv V x| ≤ C*h := by
    rw [trace_eq,Function.comp_apply,← Real.norm_eq_abs]
    exact (divergenceCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_left u pc)
  have b := (k (fderiv ℝ V x)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) u 3) pm)
  have c : |divOp ((fderiv ℝ V x).comp (fderiv ℝ V x))| ≤ C*h^2 := by
    rw [divOp_eq_divergence,← Real.norm_eq_abs,sq]
    exact (divergenceCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (((fderiv ℝ V x).opNorm_comp_le _).trans (mul_le_mul u u (norm_nonneg _) p)) pc)
  have d : |pathJac V 1 x-1-fieldDiv V x| ≤ T*h^2 := by
    have j := pow_le_pow_left₀ (abs_nonneg _) a 2
    rw [sq_abs,mul_pow] at j
    have t := mul_le_mul_of_nonneg_left l (show 0 ≤ M*h^2 by positivity)
    rw [pathJac_eq,jacSecond]
    unfold T
    apply abs_le.mpr
    constructor <;> linarith only [j,abs_le.mp c,abs_le.mp b,t,sq_nonneg (fieldDiv V x),sq_nonneg C,
        mul_nonneg pc (sq_nonneg h)]
  have m : M ≤ C+T := by unfold T; nlinarith
  refine ⟨a.trans (by nlinarith),b.trans (mul_le_mul_of_nonneg_right m (by positivity)),
    d.trans (by nlinarith [mul_nonneg pc (sq_nonneg h)]),?_⟩
  have q := mul_le_mul_of_nonneg_left l (mul_nonneg pt p)
  exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp d,abs_le.mp a,q])

end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
