/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialMasked
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTailDrive

/-! # The exact constant slow response in the cold rim -/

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

theorem Off.slow_eq (h : Off d δ) (a : 0 ≤ s) :
    ∀ᵐ z ∂volume.restrict (Sensor.rim v w Λ δ),
      slow (chargeUnit ε) L (source d s) z = slow (chargeUnit ε) L (finalSource d) z := by
  rw [Exposure.slow_eq,Exposure.slow_eq]
  exact (ae_restrict_iff' (Sensor.measurable_rim (d:=d) δ)).mpr
    ((h.read_eq (orbit_seed d a) (resting_seed d) (source_ae d a)
      (finalSource_ae d)).mono fun _ b k => b k.2)

theorem cold_slow (b : Family J x (chargeUnit ε) M 10) :
    ∃ δ > (0:ℝ), ∀ {W : Set Space} {w Λ L F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
      {S : ℝ → Ray.MatrixField} {rate : Fin 6 → ℝ → ℝ}
      (d : BalancedPulse b W S w Λ L F hi rate), ∀ s ≥ (0:ℝ),
        ∀ᵐ z ∂volume.restrict (Sensor.rim v w Λ δ),
          slow (chargeUnit ε) L (source d s) z = slow (chargeUnit ε) L (finalSource d) z := by
  obtain ⟨δ,p,h⟩ := cold_all b
  exact ⟨δ,p,fun d _ a => (h d).slow_eq a⟩

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
