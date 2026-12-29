/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelLayerPolar

/-! # The isotropic and anisotropic parts of a radial second moment -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

namespace Layer

variable {μ : Measure Space} [IsFiniteMeasure μ] {w : Space → ℝ}

theorem tracefree_cont (b : Space) : Continuous (tracefree b) := by
  unfold tracefree
  fun_prop

theorem Radial.traceless (h : Radial μ w) (b : Space) :
    (∫ u, w u * tracefree b u ∂μ) = 0 := by
  have i : Integrable (fun u => w u * ‖u‖^2) μ :=
    h.integrable (h.continuous.mul (continuous_id.norm.pow 2))
  have r : (∫ u, w u * tracefree b u ∂μ) =
      projection μ w 2 b - (‖b‖^2/3)*radiusMoment μ w 2 := by
    rw [projection,radiusMoment,← integral_const_mul,
      ← integral_sub (h.power_int 2 b) (i.const_mul _)]
    apply integral_congr_ae
    filter_upwards with u
    rw [tracefree]
    ring
  rw [r,h.second]
  ring

theorem Radial.quadrupole (h : Radial μ w) (b x : Space) :
    (∫ u, w u * (tracefree b u * ⟪x,u⟫^2) ∂μ) =
      (2/15)*radiusMoment μ w 4 * tracefree b x := by
  have i : Integrable (fun u => w u * (‖u‖^2 * ⟪x,u⟫^2)) μ := by
    have c := h.continuous
    apply h.integrable
    fun_prop
  have r : (∫ u, w u * (tracefree b u * ⟪x,u⟫^2) ∂μ) =
      pairedSquares μ w b x - (‖b‖^2/3)*(∫ u, w u * (‖u‖^2 * ⟪x,u⟫^2) ∂μ) := by
    rw [pairedSquares,← integral_const_mul,
      ← integral_sub (h.squares_int b x) (i.const_mul _)]
    apply integral_congr_ae
    filter_upwards with u
    rw [tracefree]
    ring
  rw [r,h.squares,h.radius_pair,tracefree]
  ring

end Layer

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
