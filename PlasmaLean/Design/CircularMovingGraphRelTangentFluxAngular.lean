/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelTangentFluxVelocity

/-! # Angular generator on a smooth glancing cutoff -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval ContDiff
namespace Conduction.Transit.Flux
open Rel.Average Rel.Kernel.Local.Reaction Pulse RelJump

variable {h b R z t T L e a : ℝ} {p x u : Space}


open Bath

variable {angle : Fin 6 → ℝ → ℝ} {δ : ℝ}

theorem turn_same (d : ℝ) (k : Bath.Turn) (p : Space) : ‖Bath.turn d k p‖ = ‖p‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (turn_norm_sq d k p)

theorem gate_operator (pa : 0 < a) (e : ℝ) (s : Sample.Singular L angle) (i : Fin 6) :
    ∃ C ≥ (0:ℝ), ∀ p ∈ closedBall (0:Space) L, ∀ δ > (0:ℝ),
      |AngleTest.operator (gate e a i) p (angle i ‖p‖) δ| ≤ C := by
  obtain ⟨M,_,m⟩ := s i
  obtain ⟨d,pd,g⟩ := gate_flat pa e i
  have c : ContDiff ℝ 2 (Function.uncurry (fun _ : Spacetime => gate e a i)) :=
    ((gate_smooth e a i).of_le (by simp)).comp contDiff_snd
  obtain ⟨C,pc,k⟩ := Sample.param_op c (isCompact_singleton (x:= (0:Spacetime))) L
  have pos : 0 ≤ C*|M|/d^2 := by positivity
  refine ⟨_,pos,?_⟩
  intro p hp δ pδ
  by_cases h : ‖p‖ ≤ d
  · have u (b : ℝ) (j) : gate e a i (Bath.turn b j p) = 0 := g _ ((turn_same _ _ _).le.trans h)
    simpa only [AngleTest.operator,u,g p h,Finset.sum_const_zero,zero_div,sub_zero,abs_zero] using pos
  have p₁ : 0 < ‖p‖ := pd.trans (lt_of_not_ge h)
  have l := mem_closedBall_zero_iff.mp hp
  obtain ⟨lo,hi⟩ := m p (mem_ball_zero_iff.mpr (l.trans_lt (lt_add_one L))) (norm_pos_iff.mp p₁)
  refine (k 0 rfl p l _ _ lo pδ).trans ?_
  calc
    _ ≤ C * (|M| / ‖p‖^3) * ‖p‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hi.trans (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))) pc) p₁.le
    _ = C * |M| / ‖p‖^2 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ pd.le (le_of_not_ge h) 2)

/-- Bounds depend on the glancing tolerance and fixed kinetic data.
No strip width or angular regularization scale enters the constant. -/
structure GateBound (e a L : ℝ) (angle : Fin 6 → ℝ → ℝ) (C : ℝ) : Prop where
  pos : 0 ≤ C
  deriv : ∀ i, ∀ p ∈ closedBall (0:Space) L, ‖fderiv ℝ (gate e a i) p‖ ≤ C
  jump : ∀ i, ∀ p ∈ closedBall (0:Space) L, ∀ δ > (0:ℝ),
    |AngleTest.operator (gate e a i) p (angle i ‖p‖) δ| ≤ C

theorem gate_bound (pa : 0 < a) (e : ℝ) (s : Sample.Singular L angle) :
    ∃ C, GateBound e a L angle C := by
  choose A b g using gate_operator pa e s
  choose B k using fun i => (isCompact_closedBall (0:Space) L).exists_bound_of_continuousOn
    ((gate_smooth e a i).continuous_fderiv (by simp)).continuousOn
  let K (i) := A i + |B i|
  have pos (i : Fin 6) (_ : i ∈ Finset.univ) : 0 ≤ K i := add_nonneg (b i) (abs_nonneg _)
  have d (i : Fin 6) := Finset.single_le_sum pos (Finset.mem_univ i)
  refine ⟨∑ i, K i,Finset.sum_nonneg pos,?_,?_⟩
  · intro i p hp
    exact (k i p hp).trans ((le_abs_self _).trans ((le_add_of_nonneg_left (b i)).trans (d i)))
  intro i p hp δ pd
  exact (g i p hp δ pd).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans (d i))

end Conduction.Transit.Flux
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
