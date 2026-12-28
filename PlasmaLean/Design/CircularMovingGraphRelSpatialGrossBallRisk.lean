/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossBallSI

/-! # Explicit causal exit envelope on a round cut -/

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
open scoped ContDiff ENNReal


namespace Gross

variable (u : Space) {ρ : ℝ}

theorem ball_risk (h : 0 < ρ) :
    risk (ball u ρ) ⊆ ball u ρ \ ball u (ρ-SI.light*10) := by
  intro x hx
  refine ⟨hx.1,?_⟩
  intro k
  have a : SI.light*10 < ρ-dist x u := by linarith [mem_ball.mp k]
  have p : 0 < ρ-dist x u := (mul_pos light_pos (by norm_num : (0:ℝ) < 10)).trans a
  obtain ⟨y,g,d⟩ := mem_thickening_iff.mp (cthickening_subset_thickening' p a _ hx.2)
  rw [frontier_ball _ h.ne',mem_sphere] at g
  linarith [dist_triangle y x u,dist_comm x y]

private theorem cubic {v r : ℝ} (h : 0 < v) (k : v ≤ r) :
    r^3 - (r-v)^3 ≤ 3*v*r^2 := by
  nlinarith only [mul_nonneg (sq_nonneg v) (show 0 ≤ 3*r-v by linarith)]

/-- The shell of possible initial positions has volume fraction at
most 3 times the maximum travel distance divided by the radius. -/
theorem ball_thin (h : 0 < ρ) : Thin (ball u ρ) (3*(SI.light*10)/ρ) := by
  have p := mul_pos light_pos (by norm_num : (0:ℝ) < 10)
  have f : volume (ball u ρ) ≠ ⊤ := isBounded_ball.measure_lt_top.ne
  refine ⟨measurableSet_ball,?_⟩
  by_cases k : SI.light*10 ≤ ρ
  · apply le_trans (measureReal_mono (ball_risk u h) (measure_ne_top_of_subset sdiff_subset f))
    rw [measureReal_sdiff (ball_subset_ball (sub_le_self _ p.le)) measurableSet_ball f,
      ball_volume _ h.le,ball_volume _ (sub_nonneg.mpr k),← sub_mul]
    apply le_trans (mul_le_mul_of_nonneg_right (cubic p k) (by positivity))
    exact le_of_eq (by field_simp)
  refine (measureReal_mono inter_subset_left f).trans (le_mul_of_one_le_left measureReal_nonneg ?_)
  exact (one_le_div h).mpr (by linarith)

end Gross

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
