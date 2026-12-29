/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelLayerSecond

/-! # The fourth-order Cauchy identity before taking a trace -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

namespace Layer

variable {μ : Measure Space} [IsFiniteMeasure μ] {w : Space → ℝ}

def pairedSquares (μ : Measure Space) (w : Space → ℝ) (x y : Space) :=
  ∫ u, w u * (⟪x,u⟫^2 * ⟪y,u⟫^2) ∂μ

theorem Radial.squares_int (h : Radial μ w) (x y : Space) :
    Integrable (fun u => w u * (⟪x,u⟫^2 * ⟪y,u⟫^2)) μ := by
  have c := h.continuous
  apply h.integrable
  fun_prop

theorem Radial.raw_fourth (h : Radial μ w) (x y : Space) :
    pairedSquares μ w x y =
      projection μ w 4 (axis 0) / 3 * (‖x‖^2 * ‖y‖^2 + 2*⟪x,y⟫^2) := by
  have r : 12 * pairedSquares μ w x y =
      (projection μ w 4 (x+y) + projection μ w 4 (x-y)) -
      (2*projection μ w 4 x + 2*projection μ w 4 y) := by
    have j : Integrable (fun u => w u * ⟪x+y,u⟫^4 + w u * ⟪x-y,u⟫^4) μ :=
      (h.power_int 4 (x+y)).add (h.power_int 4 (x-y))
    have k : Integrable (fun u => 2 * (w u * ⟪x,u⟫^4) + 2 * (w u * ⟪y,u⟫^4)) μ :=
      ((h.power_int 4 x).const_mul 2).add ((h.power_int 4 y).const_mul 2)
    unfold pairedSquares projection
    rw [← integral_const_mul,← integral_add (h.power_int 4 _) (h.power_int 4 _),
      ← integral_const_mul,← integral_const_mul,← integral_add
        ((h.power_int 4 x).const_mul 2) ((h.power_int 4 y).const_mul 2),← integral_sub j k]
    apply integral_congr_ae
    filter_upwards with u
    rw [inner_add_left,inner_sub_left]
    ring
  rw [h.project 4 (x+y),h.project 4 (x-y),h.project 4 x,h.project 4 y,
    show ‖x+y‖^4 = (‖x+y‖^2)^2 by ring,show ‖x-y‖^4 = (‖x-y‖^2)^2 by ring,
    norm_add_sq_real,norm_sub_sq_real] at r
  linarith only [r]

theorem Radial.radius_pair (h : Radial μ w) (x : Space) :
    (∫ u, w u * (‖u‖^2 * ⟪x,u⟫^2) ∂μ) = radiusMoment μ w 4 / 3 * ‖x‖^2 := by
  have l : Radial μ (fun u => w u * ‖u‖^2) :=
    ⟨h.spherical,h.bounded,h.continuous.mul (continuous_id.norm.pow 2),
      fun e u => by rw [h.invariant e,e.norm_map]⟩
  have j := l.second x
  simp only [projection,radiusMoment,mul_assoc,← pow_add] at j
  exact j

end Layer

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
