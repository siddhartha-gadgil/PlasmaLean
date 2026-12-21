/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularFrameBands
public import PlasmaLean.Design.CircularFrameReality
public import PlasmaLean.Design.CircularFrameTrace

/-! # The nonlinear remainder inside the analytic tube -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

variable {P : Angles → Angles} {X : ℂ → Angles} {q : Angles → ℂ}
  {Ω b M K γ e σ J R : ℝ}

def stepRadius (M K e σ : ℝ) := radiusCost M K * e / σ^4

def nonlinearCost (M K L J : ℝ) :=
  stepCost K L (M^4) (3*M^4) (J*(radiusCost M K)^2)

namespace StepData
variable (h : StepData P X q Ω b M K γ e J R)
include h

theorem taylor {z : ℂ} (hz : |z.im| < b) (pg : 0 ≤ γ) (p : 0 < σ)
    (fits : stepRadius M K e σ ≤ R) {v : Angles} (mv : ‖v‖ ≤ stepRadius M K e σ) :
    ‖P (X z + v) - (P (X z) + jac P X z v)‖ ≤ γ*e^2*(J*(radiusCost M K)^2)/σ^8 := by
  have right : X z + v ∈ Metric.closedBall (X z) R := by
    rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left]
    exact mv.trans fits
  have sub := (convex_closedBall (X z) R).segment_subset (Metric.mem_closedBall_self h.pr.le) right
  apply move_error (M := 2*M^2) (K := K) pg h.pj p mv
  · intro y hy
    have d := h.tube z hz y (sub hy)
    exact ⟨d.1,d.2.1⟩
  · exact fun y hy => (h.tube z hz y (sub hy)).2.2

theorem displacement {z : ℂ} (hz : |z.im| < b) (pe : 0 ≤ e) (p : 0 < σ) (u : σ ≤ 1)
    {ξ η : ℂ} (bx : ‖ξ‖ ≤ 48*tangentCost K*e/σ^4) (by' : ‖η‖ ≤ normalCost K*e/σ^2) :
    ‖moving X q z (ξ,η)‖ ≤ stepRadius M K e σ :=
  move_bound (by positivity : 0 ≤ 2*M^2) h.pk pe p u (h.moving_bound hz) bx by'

end StepData

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
