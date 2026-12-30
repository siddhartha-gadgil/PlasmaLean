/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumAttenuate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumPrimitive
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumAnalyticIdentity

/-! # An analytic formula for the integrated helium signal -/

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

def packetWave (d : BalancedPulse b W S w Λ L F hi rate) :=
  wave (chargeUnit ε) L dipole (pick square) (source d 0)

def prompt (a : Rates) (d : BalancedPulse b W S w Λ L F hi rate) :=
  response (a.restSlow (chargeUnit ε) L) (a.restFast (chargeUnit ε) L)
    (fun _ => source d 0)

theorem packet_analytic (d : BalancedPulse b W S w Λ L F hi rate) :
    AnalyticOnNhd ℝ (packetWave d) univ :=
  analytic_wave _ _ dipole_mask square_mask _

theorem formula (a : Rates) (d : BalancedPulse b W S w Λ L F hi rate)
    (k : a.k 4 = 1) (p : 0 < s) :
    (s^2/2) • prompt a d s =
      (s^2/2) • a.restSlow (chargeUnit ε) L (source d 0) +
        s • read (chargeUnit ε) L (pick time) (source d 0) -
        read (chargeUnit ε) L (pick square) (source d 0) + packetWave d s := by
  exact primitive (S:=a.restSlow (chargeUnit ε) L) (A:=a.restFast (chargeUnit ε) L)
    p dipole_mask.meas (fun _ => (freq_pos _).le) square_mask time_mask unit_mask
      square_mul time_mul (fun _ h => attenuate a d k h)

end Helium

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
