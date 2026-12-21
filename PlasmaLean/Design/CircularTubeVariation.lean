/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTubePatch

/-! # The shifted reference point controls the density variation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

variable {P : Angles → Angles} {q : Angles → ℂ} {y : Angles} {B : ℝ}

theorem patch_variation {D d : ℝ} {x y a b : Angles}
    (pa : ∀ z ∈ Metric.closedBall a D, Patch P q z B)
    (pb : ∀ z ∈ Metric.closedBall b D, Patch P q z B)
    (eq : P a = b) (pos : 0 ≤ B) (le : d ≤ D) (tiny : B*d ≤ D)
    (hx : ‖x-a‖ ≤ d) (hy : ‖y-b‖ ≤ d) :
    ‖q (P x) - q y‖ ≤ B * ‖P x - y‖ := by
  have cx : x ∈ Metric.closedBall a D := Metric.mem_closedBall.mpr
    (by rw [dist_eq_norm]; exact hx.trans le)
  have cy : y ∈ Metric.closedBall b D := Metric.mem_closedBall.mpr
    (by rw [dist_eq_norm]; exact hy.trans le)
  have cp : P x ∈ Metric.closedBall b D := by
    rw [Metric.mem_closedBall,dist_eq_norm,← eq]
    have pD := (norm_nonneg _).trans (hx.trans le)
    have lip := (convex_closedBall a D).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (pa z hz).dp) (fun z hz => (pa z hz).ret)
      (Metric.mem_closedBall_self pD) cx
    exact lip.trans ((mul_le_mul_of_nonneg_left hx pos).trans tiny)
  exact (convex_closedBall b D).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (pb z hz).dq) (fun z hz => (pb z hz).grad) cy cp

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
