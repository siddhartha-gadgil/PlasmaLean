/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelLayerFourth

/-! # Fully multilinear spherical Cauchy identity -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

namespace Layer

variable {μ : Measure Space} [IsFiniteMeasure μ] {w : Space → ℝ}

def pairSquare (μ : Measure Space) (w : Space → ℝ) (a b x : Space) :=
  ∫ u, w u * (⟪a,u⟫ * ⟪b,u⟫ * ⟪x,u⟫^2) ∂μ

theorem Radial.cross (h : Radial μ w) (a b x : Space) :
    pairSquare μ w a b x = radiusMoment μ w 4 / 15 *
      (⟪a,b⟫ * ‖x‖^2 + 2 * ⟪a,x⟫ * ⟪b,x⟫) := by
  have r : 4 * pairSquare μ w a b x =
      pairedSquares μ w (a+b) x - pairedSquares μ w (a-b) x := by
    rw [pairSquare,pairedSquares,pairedSquares,← integral_const_mul,
      ← integral_sub (h.squares_int _ _) (h.squares_int _ _)]
    apply integral_congr_ae
    filter_upwards with u
    rw [inner_add_left,inner_sub_left]
    ring
  rw [h.squares,h.squares,norm_add_sq_real,norm_sub_sq_real,inner_add_left,inner_sub_left] at r
  linarith only [r]

theorem Radial.cauchy (h : Radial μ w) (a b x y : Space) :
    (∫ u, w u * (⟪a,u⟫ * ⟪b,u⟫ * ⟪x,u⟫ * ⟪y,u⟫) ∂μ) =
      radiusMoment μ w 4 / 15 *
        (⟪a,b⟫ * ⟪x,y⟫ + ⟪a,x⟫ * ⟪b,y⟫ + ⟪a,y⟫ * ⟪b,x⟫) := by
  have i (z : Space) : Integrable (fun u => w u * (⟪a,u⟫ * ⟪b,u⟫ * ⟪z,u⟫^2)) μ := by
    have c := h.continuous
    apply h.integrable
    fun_prop
  have r : 4 * (∫ u, w u * (⟪a,u⟫ * ⟪b,u⟫ * ⟪x,u⟫ * ⟪y,u⟫) ∂μ) =
      pairSquare μ w a b (x+y) - pairSquare μ w a b (x-y) := by
    rw [pairSquare,pairSquare,← integral_const_mul,← integral_sub (i _) (i _)]
    apply integral_congr_ae
    filter_upwards with u
    rw [inner_add_left,inner_sub_left]
    ring
  rw [h.cross,h.cross,norm_add_sq_real,norm_sub_sq_real,
    inner_add_right,inner_add_right,inner_sub_right,inner_sub_right] at r
  linarith only [r]

end Layer

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
