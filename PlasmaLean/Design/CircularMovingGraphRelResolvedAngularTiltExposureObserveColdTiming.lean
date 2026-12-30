/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveColdJoint

/-! # A three-rate interval for all directions on cold detectors -/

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


namespace Sensor

/-- Every subwindow of the cold rim containing a fixed smaller rim shares
the three-rate time estimate, including the whole rim when γ = δ. -/
theorem Polarized.cold_timing {m : ℝ → ℝ} {C γ η : ℝ}
    (h : Polarized d m C) (o : Exposure.Off d δ) (q : 0 < γ)
    (j : η ∈ Ioo (0:ℝ) 1) :
    ∃ R > (0:ℝ), ∃ a ∈ Ioc (0:ℝ) 1, ∃ B > (0:ℝ),
    ∀ ξ : Fin 6 → ℝ, (∀ i, 0 ≤ ξ i) →
    ∀ y : BalancedPulse b W S w Λ L F hi (fun i z => ξ i/z^3), ∀ r : Measurement y,
      let k := 1+ξ 0+ξ 2
      let l := Exposure.coldEarly R ξ
      (a*k/l)/k = a/l ∧
      ∀ D : Set Space, MeasurableSet D → rim v w Λ γ ⊆ D → D ⊆ rim v w Λ δ →
      ∀ e : Space, ‖e‖ = 1 →
        TimeBand (measuredJoules y D e r) (price D e (affine d (ξ 0) (ξ 2))) η k (a*k/l) B := by
  obtain ⟨R,i,a,u,z⟩ := o.joint d (h.positive γ q) j.1 j.2
  refine ⟨R,i,a,u,lateBound (linearPrice b w Λ L) (m γ) η,?_,?_⟩
  · unfold lateBound
    positivity
  intro ξ p y r k l
  have v : 0 < k := by unfold k; have := p 0; have := p 2; positivity
  refine ⟨by field_simp,?_⟩
  intro D h₁ h₂ h₃ e n
  exact z ξ p y r D h₁ h₃ e n (h.bounds γ q D h₂ e n _ (p 0) _ (p 2)).1

end Sensor

end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
