/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumAnalyticExp

/-! # Analytic dependence of the cut current on exposure -/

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

/-- The ordinary exponential in the velocity test is the exponential of one
bounded operator on the common phase space. -/
theorem wave_eq (q L : ℝ) {r f : Species.Momentum → ℝ} {R F : ℝ}
    (m : Mask r R) (n : Mask f F) (X : PhaseHilbert) (s : ℝ) :
    wave q L r f X s = current q L (n.transform (NormedSpace.exp ((-s) • m.transform) X)) := by
  rw [n.read]
  unfold wave read
  symm
  apply read_congr q L (n.mem _)
  filter_upwards [exponential_ae m X s] with z e
  rw [e,mul_assoc]

/-- Analytic continuation holds in the Maxwell norm, including through zero. -/
theorem analytic_wave (q L : ℝ) {r f : Species.Momentum → ℝ} {R F : ℝ}
    (m : Mask r R) (n : Mask f F) (X : PhaseHilbert) :
    AnalyticOnNhd ℝ (wave q L r f X) univ := by
  rw [show wave q L r f X = fun s =>
    current q L (n.transform (NormedSpace.exp ((-s) • m.transform) X)) from
      funext (wave_eq q L m n X)]
  intro s _
  let ev := ContinuousLinearMap.apply ℝ PhaseHilbert X
  have a : AnalyticAt ℝ (fun t : ℝ => (-t) • m.transform) s :=
    analyticAt_id.fun_neg.fun_smul analyticAt_const
  have e := (NormedSpace.exp_analytic (𝕂:=ℝ) _).comp a
  have o := (ev.analyticAt _).comp e
  exact ((current q L).analyticAt _).comp ((n.transform.analyticAt _).comp o)

end Helium

end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
