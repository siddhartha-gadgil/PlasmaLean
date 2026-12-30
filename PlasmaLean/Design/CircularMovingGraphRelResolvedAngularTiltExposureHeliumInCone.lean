/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumEdgeLocal

/-! # The smoothed current inherits the cone of the contributing currents -/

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


namespace Exposure

namespace Helium

open Rel.Transfer Rel.Kernel.Local.Reaction

open Velocity LaunchStress

theorem in_cone (u : Traces v) {r κ : ℝ} (h : 0 < r) (k : 0 < κ) {z E : Space}
    (m : ∀ y ∈ ball z r, κ*‖u.weight y‖ < ⟪E,u.weight y⟫) :
    κ*‖sheetCurrent r (sheets v) u.weight z‖ ≤
      ⟪E,sheetCurrent r (sheets v) u.weight z⟫ := by
  let G (y : Space) := Mollifier.density r (z-y) • u.weight y
  have i : Integrable G (sheets v) := by
    obtain ⟨M,a⟩ := (Mollifier.smooth r).continuous.bounded_above_of_compact_support
      (Mollifier.compact h)
    exact u.integrable.bdd_smul M
      ((Mollifier.smooth r).continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun _ => a _)
  rw [sheetCurrent,← integral_inner i]
  apply le_trans (mul_le_mul_of_nonneg_left
    (norm_integral_le_integral_norm (μ:=sheets v) G) k.le)
  rw [← integral_const_mul]
  apply integral_mono (i.norm.const_mul κ) (i.const_inner E)
  intro y
  change κ*‖Mollifier.density r (z-y) • u.weight y‖ ≤ ⟪E,Mollifier.density r (z-y) • u.weight y⟫
  rw [norm_smul,real_inner_smul_right,Real.norm_of_nonneg (Mollifier.nonneg h _),
    mul_left_comm]
  by_cases j : y ∈ ball z r
  · exact mul_le_mul_of_nonneg_left (m y j).le (Mollifier.nonneg h _)
  rw [Mollifier.zero h (show r ≤ ‖z-y‖ by
    rw [← dist_eq_norm,dist_comm]; exact le_of_not_gt j),zero_mul,zero_mul]

end Helium

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
