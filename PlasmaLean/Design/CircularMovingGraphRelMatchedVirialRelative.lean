/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedVirialEdge

/-! # A uniform quantitative lower bound for the launch electron excess -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground InnerProductSpace
open scoped Classical
open Mollifier Mollifier.Residual LaunchStress

namespace Virial

variable {τ β : ℝ} {v : Device τ β} {r M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}

open Kernel Resolved Resolved.WallPhysical
open Resolved.WallPhysical.Fast
open Mild.Pulse.Spatial

variable {c ε w Λ : ℝ} {x : Zone v.a c 1}
    {b : Family J x (chargeUnit ε) M 10} {W : Set Space} {D : ℝ → Ray.MatrixField}
    (d : Loaded b W D w Λ)

/-- The volume-equivalent nominal inventory never exceeds the
geometric outer volume. -/
theorem volume_bound (v : Device τ β) :
    Stability.pulseVolume v.v ≤ volume.real (outsideRegion v) := by
  have f : volume (outsideRegion v) < ⊤ := (measure_mono subset_closure).trans_lt v.v.dom.co.measure_lt_top
  have a := measureReal_mono v.v.dom.nested f.ne
  unfold Stability.pulseVolume outsideRegion
  rw [measureReal_sdiff v.v.dom.nested v.v.dom.oi.measurableSet f.ne]
  linarith only [a]

include d

/-- The launch family already supplies an enclosing reference radius. -/
theorem family_radius (z) (h : z ∈ cthickening (w/Λ) (outsideRegion v)) : ‖z‖ ≤ b.R := by
  have m := closure_minimal (b.volume d.length d.thin) isClosed_closedBall
  rw [gas,expand_layer d.length,expand_closure d.length,
    closure_thickening (div_pos d.width d.length)] at m
  have t := mem_closedBall_zero_iff.mp (m ((expand_mem d.length).mpr h))
  rw [norm_smul,Real.norm_of_nonneg d.length.le] at t
  exact le_of_mul_le_mul_left t d.length

/-- The geometric and magnetic margins add. The reference volume here
is the full outer core, counted only once. -/
theorem margin :
    Stability.pulseVolume v.v + bonus v (w/Λ) +
      w/Λ * volume.real (outsideRegion v) / (8 * (w/Λ) + 1050 * b.R) ≤
      Width.electrons J x D (w/Λ) := by
  rw [decomposition d]
  exact add_le_add le_rfl (edge_cost d b.positive.2.2.2.2.2.le (family_radius d))

/-- A lower bound in terms of only the thickness ratio and the launch
family radius, valid without a limiting argument. -/
theorem relative :
    1 + (w/Λ) / (8 * (w/Λ) + 1050 * b.R) <
      Width.electrons J x D (w/Λ) / Stability.pulseVolume v.v := by
  have p := div_pos d.width d.length
  have q := b.positive.2.2.2.2.2
  have e := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (volume_bound v) p.le)
    (show 0 ≤ 8 * (w/Λ) + 1050 * b.R by positivity)
  rw [lt_div_iff₀ (pulse_pos v),add_mul,one_mul,div_mul_eq_mul_div]
  linarith only [e,margin d,(surplus d).1]

end Virial
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
