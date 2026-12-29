/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelLayerRadial

/-! # Second moments of a spherical measure and polarization -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

namespace Layer

variable {μ : Measure Space} [IsFiniteMeasure μ] {w : Space → ℝ}

theorem Radial.power_int (h : Radial μ w) (n : ℕ) (x : Space) :
    Integrable (fun u => w u * ⟪x,u⟫^n) μ := by
  have c := h.continuous
  apply h.integrable
  fun_prop

theorem Radial.second (h : Radial μ w) (x : Space) :
    projection μ w 2 x = radiusMoment μ w 2 / 3 * ‖x‖^2 := by
  have r : radiusMoment μ w 2 = ∑ i, projection μ w 2 (axis i) := by
    simp only [projection,radiusMoment]
    rw [← integral_finsetSum Finset.univ (f:=fun i u => w u * ⟪axis i,u⟫^2)
      (fun i _ => h.power_int _ _)]
    apply integral_congr_ae
    filter_upwards with u
    rw [← Finset.mul_sum,axis_sum]
  have a (i : Fin 3) : projection μ w 2 (axis i) = projection μ w 2 (axis 0) := by
    rw [h.project 2 (axis i),unit_axis,one_pow,one_mul]
  simp only [a,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at r
  rw [h.project 2 x,r]
  ring

theorem Radial.pair (h : Radial μ w) (x y : Space) :
    (∫ u, w u * (⟪x,u⟫ * ⟪y,u⟫) ∂μ) = radiusMoment μ w 2 / 3 * ⟪x,y⟫ := by
  have r : 4 * (∫ u, w u * (⟪x,u⟫ * ⟪y,u⟫) ∂μ) =
      projection μ w 2 (x+y) - projection μ w 2 (x-y) := by
    rw [projection,projection,← integral_sub (h.power_int 2 _) (h.power_int 2 _),
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    rw [inner_add_left,inner_sub_left]
    ring
  rw [h.second,h.second,norm_add_sq_real,norm_sub_sq_real] at r
  linarith only [r]

end Layer

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
