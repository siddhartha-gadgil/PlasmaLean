/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVacuumStressSign
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVacuumStressRegular
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularOpposed

/-! # Compact continuously differentiable physical stress tests on the launch -/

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

namespace Resolved.Onset
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}

open Pulse Pulse.Spatial Angular LaunchStress
open Velocity

variable {b : Family J x (chargeUnit ε) M 10}
  (d : BalancedPulse b W S w Λ L F hi rate)

include d

theorem stress_as_moment (e : Space) :
    let Y := J.state w Λ (S (w/Λ))
    Velocity.stress (calibrated x) Y e =
      (chargeUnit ε)⁻¹ • Velocity.moment (launch x (chargeUnit ε) Y) (streamRow (chargeUnit ε) e) := by
  intro Y
  obtain ⟨z,g⟩ := (current_occurs d).exists
  have p := (current_active d.profile.data z g).1
  rw [Velocity.moment_eq d.profile.data (fun y => (initial_scale d y).1) (initial_symm d) e]
  funext y
  rw [Pi.smul_apply,inv_smul_smul₀ p]

theorem stress_smooth (e : Space) :
    ContDiff ℝ 1 (Velocity.stress (calibrated x) (J.state w Λ (S (w/Λ))) e) := by
  rw [stress_as_moment d e]
  exact contDiff_const.smul (Velocity.moment_smooth (launch_test d.profile.data) (streamRow_cont ..))

theorem stress_compact (e : Space) :
    HasCompactSupport (Velocity.stress (calibrated x) (J.state w Λ (S (w/Λ))) e) := by
  rw [stress_as_moment d e]
  exact (Velocity.moment_compact (launch_test d.profile.data)
    (streamRow (chargeUnit ε) e)).smul_left (f:=fun _ => (chargeUnit ε)⁻¹)

end Resolved.Onset
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
