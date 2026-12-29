/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxWindow

/-! # Geometrically weighted velocity moments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Relaxation

namespace Window
open Rel.Average
variable (w : Window)

def weight (n : ℕ) (p : Space) := w.gate p * w.q p ^ n

def component (n : ℕ) (m : ℝ) (E p : Space) :=
  w.weight n p * ⟪V m p,E⟫

variable {m : ℝ} {E p : Space}

theorem weight_smooth (n : ℕ) : ContDiff ℝ ∞ (w.weight n) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases h : p = 0
  · subst p
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds (0:Space) w.pa] with y hy
    rw [weight,w.small (mem_ball_zero_iff.mp hy).le,zero_mul]
  have d : ContDiffAt ℝ ∞ (fun y : Space => ‖y‖) p :=
    contDiffAt_id.norm ℝ h
  exact w.smooth.contDiffAt.mul
    ((contDiffAt_const.sub (contDiffAt_const.div (d.pow 3)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr h)))).pow n)

theorem component_smooth (n : ℕ) (hm : 0 < m) (E : Space) :
    ContDiff ℝ ∞ (w.component n m E) :=
  (w.weight_smooth n).mul ((V_smooth hm).inner ℝ contDiff_const)

theorem component_large (n : ℕ) (h : 2*w.R ≤ ‖p‖) :
    w.component n m E p = 0 := by
  rw [component,weight,w.large h,zero_mul,zero_mul]

theorem component_compact (n : ℕ) (m : ℝ) (E : Space) :
    HasCompactSupport (w.component n m E) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:Space) (2*w.R))
  intro p hp
  exact w.component_large n (lt_of_not_ge (fun h => hp (mem_closedBall_zero_iff.mpr h))).le

theorem weight_bound (n : ℕ) (p : Space) : |w.weight n p| ≤ w.ρ^n := by
  by_cases h : w.gate p = 0
  · rw [weight,h,zero_mul,abs_zero]
    exact pow_nonneg w.ratio.1 _
  obtain ⟨lo,hi⟩ := w.q_bounds h
  rw [weight,abs_mul,abs_of_nonneg (w.gate_bounds p).1,abs_of_nonneg (pow_nonneg lo _)]
  exact (mul_le_of_le_one_left (pow_nonneg lo _) (w.gate_bounds p).2).trans
    (pow_le_pow_left₀ lo hi _)

theorem component_bound (n : ℕ) (hm : 0 < m) (E p : Space) :
    |w.component n m E p| ≤ w.ρ^n * ‖E‖ := by
  rw [component,abs_mul]
  refine mul_le_mul (w.weight_bound n p) ?_ (abs_nonneg _) (pow_nonneg w.ratio.1 _)
  exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (V_bound hm _))

end Window

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
