/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMomentStream
public import PlasmaLean.Design.CircularMovingGraphRelRetardedAngularBound

/-! # Momentum costs for longitudinal current probes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal

namespace Column

/-- Projection to the tangent plane of the column. -/
def tangent : Space →L[ℝ] Space :=
  ContinuousLinearMap.id ℝ Space - (EuclideanSpace.proj 2 : Space →L[ℝ] ℝ).smulRight axis

theorem tangent_apply (v : Space) : tangent v = v - v 2 • axis := rfl

variable {m q : Fin 6 → ℝ} {σ L : ℝ} {j : Fin 3} {r : Fin 6 → ℝ → ℝ}

/-- At a fixed stop the longitudinal multipliers and their derivatives
are uniformly bounded. The estimate also includes the stationary mode. -/
theorem weight_bounds (pm : ∀ i, 0 < m i) (h : Mode σ j) (q : Fin 6 → ℝ) (L : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ i, ∀ p ∈ closedBall (0:Space) L,
      ‖weight m q σ j i p‖ ≤ A ∧ ‖fderiv ℝ (weight m q σ j i) p‖ ≤ A := by
  have c (i : Fin 6) : Continuous (fun x =>
      ‖weight m q σ j i x‖ + ‖fderiv ℝ (weight m q σ j i) x‖) :=
    (weight_smooth pm h i).continuous.norm.add
      ((weight_smooth pm h i).continuous_fderiv (by simp)).norm
  choose B b using fun i => (isCompact_closedBall (0:Space) L).exists_bound_of_continuousOn
    (c i).continuousOn
  refine ⟨∑ i, |B i|,by positivity,fun i p hp => ?_⟩
  have k := (b i p hp).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f:=fun i => |B i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)))
  rw [Real.norm_of_nonneg (by positivity)] at k
  exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans k,
    (le_add_of_nonneg_left (norm_nonneg _)).trans k⟩

private theorem weight_step (pm : ∀ i, 0 < m i) (h : Mode σ j) (q : Fin 6 → ℝ)
    (L : ℝ) (i : Fin 6) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ p : Space, ‖p‖ ≤ L → ∀ a δ : ℝ, 0 ≤ a → 0 < δ →
      |AngleTest.operator (weight m q σ j i) p a δ| ≤ D * a * ‖p‖ := by
  let F := fun _ : Spacetime => weight m q σ j i
  have sm : ContDiff ℝ 2 (Function.uncurry F) :=
    ((weight_smooth pm h i).of_le (by simp)).comp contDiff_snd
  obtain ⟨D,p,d⟩ := Pulse.Sample.param_op (f:=F) sm (isCompact_singleton (x:=(0:Spacetime))) L
  exact ⟨D,p,d _ (mem_singleton _)⟩

/-- The symmetric jump operator on the longitudinal multiplier has an
integrable singularity in three momentum dimensions. This bound holds
for every positive jump time step and does not involve its reciprocal. -/
theorem weight_operator (pm : ∀ i, 0 < m i) (h : Mode σ j) (q : Fin 6 → ℝ)
    (sg : Pulse.Sample.Singular L r) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ i, ∀ p ∈ closedBall (0:Space) L, p ≠ 0 →
      ∀ δ > 0, |AngleTest.operator (weight m q σ j i) p (r i ‖p‖) δ| ≤ A / ‖p‖^2 := by
  choose D pd d using weight_step pm h q L
  choose M m0 using sg
  refine ⟨∑ i, |D i * M i|,by positivity,fun i p hp np δ pδ => ?_⟩
  have l := mem_closedBall_zero_iff.mp hp
  obtain ⟨u,v⟩ := (m0 i).2 p (mem_ball_zero_iff.mpr (lt_add_of_le_of_pos l one_pos)) np
  have b := d i p l _ δ u pδ
  have pp := norm_pos_iff.mpr np
  have t : D i * M i ≤ ∑ n, |D n * M n| := (le_abs_self _).trans
    (Finset.single_le_sum (f:=fun n => |D n * M n|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  refine b.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v (pd i))
    pp.le).trans ?_)
  calc
    _ = D i * M i / ‖p‖^2 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right t (sq_nonneg _)

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
