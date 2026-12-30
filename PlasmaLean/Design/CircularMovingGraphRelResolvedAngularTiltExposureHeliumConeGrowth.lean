/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumConePatch
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumGrowth

/-! # Directional growth of the analytic low-energy packet -/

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
open LaunchStress
open Bath (Direction)
open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open Rel.Collision (Incident)
variable {i : Incident} {p q j : Space} {o : Direction} {a : ℝ}
variable {f : ℝ → ℝ}

theorem projected_growth (d : BalancedPulse b W S w Λ L F hi rate)
    (p : 0 < ε) (A : Set Space) (E : Space) (j : SignOn d A E) :
    ¬ Tendsto (fun n : ℕ =>
      Real.exp (-freq 1950*(n:ℝ)) • Sensor.probe A E (packetWave d (-(n:ℝ))))
      atTop (𝓝 0) := by
  intro h
  have a := ((Sensor.probe A E).continuous.tendsto 0).comp
    (decay (chargeUnit ε) L (source d 0))
  rw [map_zero] at a
  have v := h.sub a
  rw [sub_zero] at v
  apply projected d p A E j (fun n => signedPart n) (fun _ => signed_meas _)
    (fun n => ⟨_,fun x => by
      rw [Real.norm_eq_abs]; exact signed_bound (Nat.cast_nonneg n) x⟩)
    (square 1) (square_pos _) (fun n => signed_ge (Nat.cast_nonneg n)) (fun _ => signed_zero _)
  apply v.congr'
  filter_upwards with n
  rw [Function.comp_apply,← map_smul,← map_sub,packetWave,
    split_wave _ _ _ (Nat.cast_nonneg n),add_sub_cancel_right]
  rfl

end Helium
end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
