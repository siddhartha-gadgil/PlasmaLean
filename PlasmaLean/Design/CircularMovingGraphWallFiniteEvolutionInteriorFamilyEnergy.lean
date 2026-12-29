/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorFamilyWindow

/-! # Exact launch energy and the unweighted Sobolev bound -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Interior.MHD

open Hyperbolic

variable {μ p ρ γ T t R : ℝ} {a x : Space}
    {χ : Space → ℝ} {B V : Space → Space} {u : ℝ → Profile Index}
    {I : Set ℝ} {Ω : Set Space}

variable {C τ L : ℝ} {r : 0 < R}

/-- Sum of the square integrals of the three components and all
ordered coordinate derivatives through order eight. -/
def h8Sq (V : Space → Space) :=
  ∑ w ∈ words 8, ∑ i, ∫ x, Hyperbolic.D w (fun y => V y i) x ^ 2

theorem zero_derivative (w : List (Fin 3)) :
    Hyperbolic.D w (fun _ => 0) = fun _ => 0 := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [Hyperbolic.D,ih]

@[simp] theorem h8Sq_zero : h8Sq 0 = 0 := by
  simp [h8Sq,zero_derivative]

theorem initial_density (a : Space) (r : 0 < R) (V B : Space → Space) (x : Space) :
    initial a r V B x den = 0 := by
  change (cutoff a r x) * (1-1) = 0
  ring

theorem initial_velocity (r : 0 < R) (l : tsupport V ⊆ ball a R)
    (B : Space → Space) (x : Space) (i : Fin 3) : initial a r V B x (vel i) = V x i := by
  by_cases m : x ∈ ball a R
  · rw [initial_eq a r V B ((ball_subset_closedBall (ball_subset_ball
       (by linarith : R ≤ 4*R) m)))]
    rfl
  change cutoff a r x * V x i = V x i
  rw [image_eq_zero_of_notMem_tsupport (fun h => m (l h))]
  simp

theorem initial_magnetic (a : Space) (r : 0 < R) (V B : Space → Space)
    (x : Space) (i : Fin 3) : initial a r V B x (mag i) = cutoff a r x * B x i := rfl

theorem initial_metric (μ p ρ γ : ℝ) (a : Space) (r : 0 < R)
    (V B : Space → Space) (x : Space) (i : Fin 3) :
    metric μ p ρ γ (vel i) (initial a r V B x) = μ * ρ := by
  change μ * ρ * clip _ = _
  simp [clip,initial_density]

theorem expansion (μ p ρ γ : ℝ) (r : 0 < R) (l : tsupport V ⊆ ball a R)
    (B : Space → Space) :
    Hyperbolic.energy (metric μ p ρ γ) (initial a r V B) =
      μ * ρ * h8Sq V + h8Sq ((cutoff a r : Space → ℝ) • B) := by
  rw [Hyperbolic.energy,h8Sq,h8Sq,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  rw [Fintype.sum_sum_type,Fintype.sum_unique,Fintype.sum_sum_type]
  have j : (Sum.inl default : Index) = den := rfl
  simp only [j,initial_density,zero_derivative,zero_pow (by decide : 2 ≠ 0),
    mul_zero,integral_zero,zero_add]
  rw [Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    change (∫ x, metric μ p ρ γ (vel i) (initial a r V B x) *
      Hyperbolic.D w (fun y => initial a r V B y (vel i)) x ^ 2) = _
    simp only [initial_metric,initial_velocity r l,integral_const_mul]
  exact Finset.sum_congr rfl fun i _ => integral_congr_ae (Eventually.of_forall fun x =>
    one_mul _)

end Interior.MHD

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
