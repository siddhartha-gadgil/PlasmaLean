/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialSlow
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesOperators

/-! # Equality of the slow current on the common cold rim -/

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


open Velocity LaunchStress
open Rel.Transfer Rel.Kernel.Local.Reaction
open Bath (Turn)
variable {i : Fin 6} {p : Space} {f : Space → ℝ} {H : Species.Phase → ℝ}

namespace Rates
variable (a : Rates)

theorem slow_cold (h : Off d δ) (e : 0 ≤ s) :
    ∀ᵐ z ∂volume.restrict (Sensor.rim v w Λ δ),
      a.slow (chargeUnit ε) L (source d s) z = a.slow (chargeUnit ε) L (finalSource d) z := by
  rw [a.slow_eq,a.slow_eq]
  apply (ae_restrict_iff' (Sensor.measurable_rim (d:=d) δ)).mpr
  have k := orbit_seed d e
  have j := resting_seed d
  filter_upwards [toCurrent_eq (chargeUnit ε) L (a.slow_mask.mem (source d s)),
    toCurrent_eq (chargeUnit ε) L (a.slow_mask.mem (finalSource d)),
    h _ k,h _ j,Measure.ae_ae_of_ae_prod (source_ae d e),
    Measure.ae_ae_of_ae_prod (finalSource_ae d)] with z u w m n l r q
  rw [read,read,u,w,currentPart,currentPart]
  apply integral_congr_ae
  filter_upwards [m q.2,n q.2,l,r] with p m₁ m₂ e₁ e₂
  rw [e₁,e₂,drive,drive,Pi.sub_apply,Pi.sub_apply,m₁,m₂]
  by_cases t : p.1 = 1
  · simp [slowMask,t,a.t]
  rw [k.drift (z,p) t,j.drift (z,p) t]

end Rates

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
