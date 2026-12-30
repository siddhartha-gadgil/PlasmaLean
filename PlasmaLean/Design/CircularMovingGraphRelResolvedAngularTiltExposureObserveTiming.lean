/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveJoint

/-! # A common four-rate window for every measured direction -/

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

/-- All nonnegative angular rate tuples. The ash and neutron entries
do not appear in either endpoint. -/
theorem Polarized.four_timing {m : ℝ → ℝ} {C η : ℝ}
    (h : Polarized d m C) (q : 0 < δ)
    (j : η ∈ Ioo (0:ℝ) 1) :
    ∃ R > (0:ℝ), ∃ a ∈ Ioc (0:ℝ) 1, ∃ B > (0:ℝ),
    ∀ ξ : Fin 6 → ℝ, (∀ i, 0 ≤ ξ i) →
    ∀ y : BalancedPulse b W S w Λ L F hi (fun i z => ξ i/z^3), ∀ r : Measurement y,
      let k := 1+ξ 0+ξ 2
      let l := Exposure.early R ξ
      Agreement d r δ η (a*k/l) B ∧ (a*k/l)/k = a/l := by
  obtain ⟨R,o,u,g,z⟩ := Exposure.joint d (h.positive δ q) j.1 j.2
  refine ⟨R,o,u,g,lateBound (linearPrice b w Λ L) (m δ) η,?_,?_⟩
  · unfold lateBound
    positivity
  intro ξ p y r k₀ l₀
  obtain ⟨i,k⟩ := z ξ p y r
  obtain ⟨a₁,a₂,_⟩ := h.bounds δ q _ Subset.rfl (Layer.axis 0) (Layer.unit_axis _)
    _ (p 0) _ (p 2)
  have i₀ : 0 < k₀ := by unfold k₀; have := p 0; have := p 2; positivity
  refine ⟨?_,by field_simp⟩
  exact ⟨i (a₁.trans a₂),fun D h₁ l h₂ e n =>
    k D h₁ h₂ e n (h.bounds δ q D l e n _ (p 0) _ (p 2)).1⟩


end Sensor

end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
