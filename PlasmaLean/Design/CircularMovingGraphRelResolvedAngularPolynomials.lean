/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularClosure

/-! # Exact average of every linear and trace-free quadratic monomial -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Kernel
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

variable {f g : Space → ℝ} {k : Mode} {θ : ℝ} {p : Space}


theorem pure_const (c : ℝ) : Pure .scalar (fun _ => c) := by
  constructor
  · simp [parity]
  intro θ p
  simp [average,eigen,Turn]

theorem pure_linear (u : Space) : Pure .dipole (fun p => ⟪u,p⟫) := by
  constructor
  · simp [parity]
  intro θ p
  simp only [average,← inner_sum,Bath.turn_sum,real_inner_smul_right,eigen]
  ring

def square (i : Fin 3) (p : Space) := p i^2-‖p‖^2/3

theorem average_square (θ : ℝ) (i : Fin 3) (p : Space) :
    average θ (fun x => x i^2) p = Real.cos θ ^ 2*p i ^ 2 + ‖p‖^2*Real.sin θ ^ 2/3 := by
  unfold average
  rw [Fintype.sum_prod_type,EuclideanSpace.real_norm_sq_eq]
  fin_cases i <;> simp [Bath.turn,Fin.sum_univ_three] <;>
    first | linear_combination -(p 0)^2/3 * Real.sin_sq_add_cos_sq θ
          | linear_combination -(p 1)^2/3 * Real.sin_sq_add_cos_sq θ
          | linear_combination -(p 2)^2/3 * Real.sin_sq_add_cos_sq θ

theorem pure_square (i : Fin 3) : Pure .diagonal (square i) := by
  constructor
  · simp [square,parity]
  intro θ p
  have a := average_square θ i p
  simp only [average] at a
  simp only [average,square,Bath.turn_norm_sq,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Turn,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,eigen]
  linear_combination a + ‖p‖^2/3 * Real.sin_sq_add_cos_sq θ

theorem pure_mixed {i j : Fin 3} (d : i ≠ j) : Pure .mixed (fun p : Space => p i*p j) := by
  constructor
  · simp [parity]
  intro θ p
  rw [average,Fintype.sum_prod_type,eigen,two_mul θ,Real.cos_add]
  fin_cases i <;> fin_cases j <;>
    first | exact (d rfl).elim
          | simp [Bath.turn,Fin.sum_univ_three]; ring

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
