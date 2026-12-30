/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveLimit
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumZero
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltClockCurrent

/-! # Matching the frozen source with the measured launch intercept -/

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


theorem rest_intercept (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (p : ∀ i, 0 ≤ α i) (r : Measurement dc) :
    current (chargeUnit ε) L (source d₀ 0) = intercept d₀ := by
  have z : data (orbit d₀ 0) = dc.profile.data.total := by
    apply Lp.ext
    exact (datum_ae (orbit_mem d₀ 1 le_rfl)).trans
      (by rw [orbit_zero]; exact EventuallyEq.symm dc.profile.data.law)
  rw [source,current_pack _ _ (drive_mem d₀ le_rfl),drive,z,orbit_zero,
    ← intercept_actual d₀ p r]
  rfl

theorem frozen_affine (a : Rates) (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (z : a.k 4 = 0) (k : (4:Fin 6) ∉ a.lost) (t : 0 < s)
    (p : ∀ i, 0 ≤ α i) (r : Measurement dc) :
    response (a.restSlow (chargeUnit ε) L) (a.restFast (chargeUnit ε) L)
      (fun _ => source d₀ 0) s + pulseSlope d₀.profile.data α 0 =
        affine d₀ (α 0) (α 2) := by
  rw [a.rest_zero d₀ z k t,rest_intercept d₀ p r,pulseSlope_zero,affine,add_comm]


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
