/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumEdgeTangent

/-! # The exposed cap selects a positive current projection -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Tritium
open Velocity LaunchStress
open Sensor
variable {n p E t₀ : Space} {r η D₀ : ℝ}

theorem Radial.nearby (a : Radial v p n) (u : Traces v) (h : 0 < ⟪E,u.weight p⟫) :
    ∃ η > (0:ℝ), ∀ y ∈ closure (outsideRegion v),
      ‖p‖ - η < ⟪y,n⟫ → 0 < ⟪E,u.weight y⟫ := by
  have c : ContinuousAt (fun y => ⟪E,u.weight y⟫) p :=
    continuousAt_const.inner (weight_continuous u a.atEdge)
  obtain ⟨δ,i,j⟩ := Metric.mem_nhds_iff.mp (c.preimage_mem_nhds (lt_mem_nhds h))
  have w := a.radius
  refine ⟨δ^2 / (2*‖p‖),by positivity,?_⟩
  intro y q m
  have k : ‖p‖ - ⟪y,n⟫ < δ^2 / (2*‖p‖) := by linarith
  rw [lt_div_iff₀ (by positivity),mul_comm] at k
  apply j
  rw [mem_ball,dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 i.le ((a.gap _ q).trans_lt k)

theorem sheet_positive (u : Traces v) (h : 0 < r) {x : Space}
    (m : ∀ y ∈ ball x r ∩ closure (outsideRegion v), 0 < ⟪E,u.weight y⟫)
    (q : p ∈ frontier (outsideRegion v)) (b : p ∈ ball x r) :
    0 < ⟪E,sheetCurrent r (sheets v) u.weight x⟫ := by
  refine lt_of_le_of_ne ?_ (sheet_sign u h m q b).symm
  let G (y : Space) := Mollifier.density r (x-y) • u.weight y
  have i : Integrable G (sheets v) := by
    obtain ⟨M,a⟩ := (Mollifier.smooth r).continuous.bounded_above_of_compact_support
      (Mollifier.compact h)
    exact u.integrable.bdd_smul M
      ((Mollifier.smooth r).continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun _ => a _)
  rw [sheetCurrent,← integral_inner i]
  apply integral_nonneg_of_ae
  filter_upwards [u.contained] with y k
  change 0 ≤ ⟪E,Mollifier.density r (x-y) • u.weight y⟫
  rw [real_inner_smul_right]
  by_cases j : y ∈ ball x r
  · exact mul_nonneg (Mollifier.nonneg h _) (m y ⟨j,k⟩).le
  rw [Mollifier.zero h (show r ≤ ‖x-y‖ by
    rw [← dist_eq_norm,dist_comm]; exact le_of_not_gt j),zero_mul]

end Tritium

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
