/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphDriven
public import PlasmaLean.Design.CircularMovingGraphAngularStep

/-! # Compensated momentum tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Compensated
open Fields MeasureTheory Set Filter Topology Real Metric Bath
open scoped RealInnerProductSpace

def w (ε r : ℝ) := (ε^2+r^2)⁻¹
def g (ε : ℝ) (H : ℝ → ℝ) (E p : Space) :=
  H ‖p‖ * w ε ‖p‖ * ⟪p,E⟫
def test (ε : ℝ) (H : ℝ → ℝ) (E p : Space) :=
  w ε ‖p‖ * (1 + g ε H E p)

def jump (ν ε : ℝ) (H : ℝ → ℝ) (E p : Space) (h : ℝ) :=
  ((∑ k, test ε H E (Bath.turn (angularStep ν h) k p))/6-test ε H E p)/h

theorem jump_eq (ν ε : ℝ) (H : ℝ → ℝ) (E p : Space) (h : ℝ) :
    jump ν ε H E p h =
      (angularFactor (angularStep ν h)-1)/h*(w ε ‖p‖*g ε H E p) := by
  have n (k : Turn) : ‖Bath.turn (angularStep ν h) k p‖ = ‖p‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (turn_norm_sq _ _ _)
  unfold jump test g
  simp_rw [n]
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,← sum_inner,
    turn_sum,real_inner_smul_left]
  norm_num [Turn]
  ring

theorem factor_limit {ν : ℝ} (p : 0 ≤ ν) :
    Tendsto (fun h => (angularFactor (angularStep ν h)-1)/h) (𝓝[>] 0) (𝓝 (-2*ν)) := by
  have c : Continuous (fun h => angularFactor (angularStep ν h)) := by
    unfold angularFactor angularStep; fun_prop
  have l : Tendsto (fun h => angularFactor (angularStep ν h)) (𝓝[>] 0) (𝓝 1) := by
    convert (c.tendsto 0).mono_left nhdsWithin_le_nhds using 2
    norm_num [angularFactor,angularStep]
  have a := ((angular_limit p).const_mul (-2)).div (l.add_const 1) (by norm_num)
  rw [show -2*(2*ν)/(1+1) = -2*ν by ring] at a
  apply a.congr'
  filter_upwards [(l.add_const 1).eventually_ne (show 1+1 ≠ (0:ℝ) by norm_num)] with h hh
  rw [Pi.div_apply,div_eq_iff hh]
  ring

theorem jump_limit {ν : ℝ} (pν : 0 ≤ ν) (ε : ℝ) (H : ℝ → ℝ) (E p : Space) :
    Tendsto (jump ν ε H E p) (𝓝[>] 0) (𝓝 (-2*ν*(w ε ‖p‖*g ε H E p))) := by
  simp_rw [show jump ν ε H E p = _ from funext (jump_eq ν ε H E p)]
  exact (factor_limit pν).mul_const _

end PlasmaLean.Circular.Construction.Flow.Persist.Compensated
