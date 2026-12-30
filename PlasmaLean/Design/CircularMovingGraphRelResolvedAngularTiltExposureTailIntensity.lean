/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTailUniform

/-! # Failure of a constant coefficient on a common grid across all rim measurements -/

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

/-- A common grid for total intensity and all directional detectors. The
offending sample may depend on the detector and the proposed coefficient. -/
theorem intensity_gap (d : BalancedPulse b W S w Λ L F hi rate) (p : 0 < ε) (q : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, ∃ η > (0:ℝ),
      (∀ r : ℝ, ∃ s, Five t s ∧ η ≤ |‖limitField d s‖^2 - r|) ∧
      ∀ D : Set Space, Sensor.rim v w Λ δ ⊆ D → ∀ E : Space, ‖E‖ = 1 →
      ∀ r : ℝ, ∃ s, Five t s ∧ η ≤ |‖Sensor.probe D E (limitField d s)‖^2 - r| := by
  obtain ⟨m,j,l,n⟩ := signal_floor d p q
  filter_upwards [response_gap d j] with t u
  obtain ⟨η,a,g⟩ := u
  refine ⟨η,a,?_,fun D k E i => g (Sensor.probe D E) (Relaxation.probe_cap D i) (n D k E i)⟩
  exact g (ContinuousLinearMap.id ℝ MaxwellGroup.State) (by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    rw [one_mul]
    exact le_rfl) l

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
