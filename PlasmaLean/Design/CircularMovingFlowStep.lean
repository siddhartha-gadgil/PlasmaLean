/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFlowCommon
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-! # Uniform short-time complex solutions by the transport equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric PlasmaLean.Circular.Construction.Flow.Cauchy



namespace Travel


def stepOp (F : Point → Point) (z : Point) :=
  ContinuousLinearMap.apply ℂ Point (F z)

def step (F : Point → Point) (x : Point) (p : Point × ℂ) : Point :=
  Cauchy.solution (stepOp F) (fun z => z - x) p + x

theorem step_initial (F : Point → Point) (x z : Point) : step F x (z,0) = z := by
  rw [step,Cauchy.initial,sub_add_cancel]

def stepBound (r M : ℝ) := max 1 (max M r)
def stepRadius (r M : ℝ) := radius (r/2) (stepBound r M)/2

theorem stepRadius_pos {r : ℝ} (hr : 0 < r) (M : ℝ) : 0 < stepRadius r M := by
  unfold stepRadius radius stepBound
  positivity

theorem stepRadius_le {r : ℝ} (hr : 0 < r) (M : ℝ) : stepRadius r M ≤ r := by
  unfold stepRadius radius
  linarith [min_le_left (r/2) (r/2/(4*stepBound r M*Real.exp 1))]

theorem step_data {r M : ℝ} {x : Point} {F : Point → Point}
    (hr : 0 < r) (af : AnalyticOnNhd ℂ F (ball x r))
    (bd : ∀ z ∈ ball x r, ‖F z‖ ≤ M) :
    Data (stepOp F) (fun z => z-x) x (r/2) (stepBound r M) := by
  refine ⟨half_pos hr,le_max_left _ _,?_,fun _ _ => analyticAt_id.sub analyticAt_const,?_,?_⟩
  · rw [mul_div_cancel₀ _ (by norm_num)]
    intro z hz
    let L : Point →L[ℂ] ((Point →L[ℂ] Point) →L[ℂ] Point) :=
      (ContinuousLinearMap.id ℂ (Point →L[ℂ] Point)).flip
    have ha : AnalyticAt ℂ L (F z) := ContinuousLinearMap.analyticAt _ _
    exact ha.comp (af z hz)
  · rw [mul_div_cancel₀ _ (by norm_num)]
    intro z hz
    have b : ‖F z‖ ≤ stepBound r M := (bd z hz).trans ((le_max_left _ _).trans (le_max_right _ _))
    apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans b)
    intro A
    rw [mul_comm]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))
  rw [mul_div_cancel₀ _ (by norm_num)]
  intro z hz
  rw [← dist_eq_norm]
  exact (mem_ball.mp hz).le.trans ((le_max_right _ _).trans (le_max_right _ _))

theorem step_control {r M : ℝ} {x : Point} {F : Point → Point}
    (hr : 0 < r) (af : AnalyticOnNhd ℂ F (ball x r))
    (bd : ∀ z ∈ ball x r, ‖F z‖ ≤ M) :
    AnalyticOnNhd ℂ (step F x) (ball (x,0) (stepRadius r M)) ∧
    ∀ z ∈ ball (x,0) (stepRadius r M), ‖step F x z - x‖ ≤ 2*stepBound r M ∧
      fderiv ℂ (step F x) z (0,1) = fderiv ℂ (step F x) z (F z.1,0) := by
  have h := step_data hr af bd
  constructor
  · apply DifferentiableOn.analyticOnNhd_of_finiteDimensional _ isOpen_ball
    exact fun z hz => ((h.solve hz).1.add_const x).differentiableWithinAt
  intro z hz
  constructor
  · rw [step,add_sub_cancel_right]
    have geom := (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_right
      (stepBound r M)
    norm_num at geom
    have bound := fun n => h.major n z (ball_subset_ball (half_le_self h.positive.le) hz)
    exact (geom.summable.of_norm_bounded bound).hasSum.norm_le_of_bounded geom bound
  have e := (h.solve hz).2
  unfold step
  rw [fderiv_add_const]
  exact e


end Travel
end Persist
end PlasmaLean.Circular.Construction.Flow
