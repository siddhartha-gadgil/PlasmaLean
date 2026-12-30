/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesColdRest

/-! # All relative-rate profiles coincide on the cold rim in their fast current -/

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

theorem fast_seed (h : Off d δ) (e : 0 ≤ s) (k : UniformSeed d H)
    (X : PhaseHilbert) (f : X =ᵐ[Species.ν] drive d H) :
    ∀ᵐ z ∂volume.restrict (Sensor.rim v w Λ δ),
      a.fast (chargeUnit ε) L s X z = Exposure.fast (chargeUnit ε) L s X z := by
  rw [a.fast_eq _ _ e,Exposure.fast_eq _ _ e]
  apply (ae_restrict_iff' (Sensor.measurable_rim (d:=d) δ)).mpr
  filter_upwards [toCurrent_eq (chargeUnit ε) L ((a.rate_mask L e).mem X),
    toCurrent_eq (chargeUnit ε) L ((Exposure.rate_mask L e).mem X),h _ k,
    Measure.ae_ae_of_ae_prod f] with z u w m l q
  rw [read,read,u,w,currentPart,currentPart]
  apply integral_congr_ae
  filter_upwards [m q.2,l] with p m₁ e₁
  rw [e₁,a.masked_drive d k _ _ _ m₁]

theorem fast_cold (h : Off d δ) (e : 0 ≤ s) :
    ∀ᵐ z ∂volume.restrict (Sensor.rim v w Λ δ),
      a.fast (chargeUnit ε) L s (finalSource d) z =
        Exposure.fast (chargeUnit ε) L s (finalSource d) z :=
  a.fast_seed h e (resting_seed d) _ (finalSource_ae d)

theorem fast_orbit (h : Off d δ) (e : 0 ≤ s) (u : 0 ≤ t) :
    ∀ᵐ z ∂volume.restrict (Sensor.rim v w Λ δ),
      a.fast (chargeUnit ε) L s (source d t) z =
        Exposure.fast (chargeUnit ε) L s (source d t) z :=
  a.fast_seed h e (orbit_seed d u) _ (source_ae d u)

end Rates

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
