/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelLayerFourthTrace

/-! # The exact second-pair coefficient is one fifteenth -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

namespace Layer

variable {μ : Measure Space} [IsFiniteMeasure μ] {w : Space → ℝ}

theorem Radial.trace_fourth (h : Radial μ w) :
    projection μ w 4 (axis 0) = radiusMoment μ w 4 / 5 := by
  let x := axis 0
  have r : (∑ i, pairedSquares μ w (axis i) x) = radiusMoment μ w 4 / 3 * ‖x‖^2 := by
    unfold pairedSquares
    rw [← integral_finsetSum Finset.univ
      (f:=fun i u => w u * (⟪axis i,u⟫^2 * ⟪x,u⟫^2)) (fun i _ => h.squares_int _ _),
      ← h.radius_pair x]
    apply integral_congr_ae
    filter_upwards with u
    rw [← Finset.mul_sum,← Finset.sum_mul,axis_sum]
  have e : ‖x‖ = 1 := unit_axis 0
  simp only [h.raw_fourth,unit_axis,e,one_pow,one_mul,← Finset.mul_sum,
    Finset.sum_add_distrib,axis_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at r
  norm_num at r
  linarith only [r]

theorem Radial.squares (h : Radial μ w) (x y : Space) :
    pairedSquares μ w x y =
      radiusMoment μ w 4 / 15 * (‖x‖^2 * ‖y‖^2 + 2*⟪x,y⟫^2) := by
  rw [h.raw_fourth,h.trace_fourth]
  ring

theorem Radial.fourth (h : Radial μ w) (x : Space) :
    projection μ w 4 x = radiusMoment μ w 4 / 5 * ‖x‖^4 := by
  rw [h.project,h.trace_fourth,mul_comm]

end Layer

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
