/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnRotationHessian

/-! # Sharp product bound for the angular Laplacian of a radial difference kernel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff
open AngleTest Rel.Kernel

variable {f k : Space → ℝ} {F : Space → Space → ℝ}

theorem axisVelocity_sq (p : Space) :
    (∑ i, ‖axisVelocity i p‖^2) = 2*‖p‖^2 := by
  simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,axisVelocity]
  ring

theorem axisVelocity_le (p : Space) (i : Fin 3) : ‖axisVelocity i p‖ ≤ ‖p‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  fin_cases i <;>
    simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,axisVelocity] <;>
      nlinarith [sq_nonneg (p 0),sq_nonneg (p 1),sq_nonneg (p 2)]

theorem axes_product (p q : Space) :
    (∑ i, ‖axisVelocity i p‖ * ‖axisVelocity i q‖) ≤ 2*‖p‖*‖q‖ := by
  have b := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => ‖axisVelocity i p‖) (fun i => ‖axisVelocity i q‖)
  rw [axisVelocity_sq,axisVelocity_sq] at b
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  exact b.trans_eq (by ring)

theorem rot_sub_bound (d : Differentiable ℝ k) (i : Fin 3) (p q : Space) :
    |rot i (fun x => k (x-q)) p| ≤ ‖fderiv ℝ k (p-q)‖ * ‖p‖ := by
  rw [rot_sub_left d,← Real.norm_eq_abs]
  exact (ContinuousLinearMap.le_opNorm ..).trans
    (mul_le_mul_of_nonneg_left (axisVelocity_le _ _) (norm_nonneg _))

/-- The sharp dimension-three factor is the sum of the squared angular
velocities on a unit sphere. It is independent of the momentum cutoff. -/
theorem lap_sub_bound (c : ContDiff ℝ 2 k)
    (h : ∀ x y, ‖x‖ = ‖y‖ → k x = k y) (p q : Space) :
    |AngleTest.lap (fun x => k (x-q)) p| ≤ 2 * ‖fderiv ℝ (fderiv ℝ k) (p-q)‖ * ‖p‖ * ‖q‖ := by
  rw [lap_sub_hessian c h,← Real.norm_eq_abs]
  let U := fderiv ℝ (fderiv ℝ k) (p-q)
  calc
    _ ≤ ∑ i, ‖U‖ * (‖axisVelocity i p‖ * ‖axisVelocity i q‖) := by
      apply norm_sum_le_of_le
      intro i _
      rw [← mul_assoc]
      exact (ContinuousLinearMap.le_opNorm ..).trans
        (mul_le_mul_of_nonneg_right (U.le_opNorm _) (norm_nonneg _))
    _ ≤ ‖U‖ * (2*‖p‖*‖q‖) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (axes_product p q) (norm_nonneg U)
    _ = _ := by unfold U; ring


private theorem op_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Space → Space →L[ℝ] E} (c : Continuous U) (s : HasCompactSupport U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p, ‖U p‖ ≤ M := by
  obtain ⟨M,b⟩ := s.exists_bound_of_continuous c
  exact ⟨M,(norm_nonneg (U 0)).trans (b 0),b⟩

theorem lap_sub_uniform (c : ContDiff ℝ 2 k) (s : HasCompactSupport k)
    (h : ∀ x y, ‖x‖ = ‖y‖ → k x = k y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p q : Space,
      |AngleTest.lap (fun x => k (x-q)) p| ≤ C * ‖p‖ * ‖q‖ := by
  let U : Space → Space →L[ℝ] Space →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ k)
  have cu : Continuous U :=
    (c.fderiv_right (m:=1) (by norm_num)).continuous_fderiv one_ne_zero
  have su : HasCompactSupport U := (s.fderiv ℝ).fderiv ℝ
  obtain ⟨D,u,upper⟩ := op_bound cu su
  refine ⟨2*D,by positivity,fun p q => (lap_sub_bound c h p q).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (upper (p-q)) (by norm_num : (0:ℝ) ≤ 2))
    (norm_nonneg p)) (norm_nonneg q)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
