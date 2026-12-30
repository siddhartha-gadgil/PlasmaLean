/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedBoundaryLayerTiming

/-! # The reciprocal duration law for every measured high-rate launch -/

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


/-- At fixed launch and momentum cap, the same reciprocal time scale works for
the total electric energy and one fixed sensor in each separated pair. All six
rates can vary, with only the deuteron-plus-electron sum required to be large. -/
theorem sharp_timing (r₀ : Measurement dc) (p₀ : ∀ i, 0 ≤ α i)
    (a : 0 < δ) {ρ η : ℝ} (h : ρ < 1) (p : 0 < η) (q : η < 1) :
    let D := Sensor.rim v w Λ δ
    ∃ R > (0:ℝ), ∃ A ∈ Ioc (0:ℝ) 1, ∃ C > (0:ℝ),
    (∀ ξ : Fin 6 → ℝ, (∀ i, 0 ≤ ξ i) →
      ∀ d : BalancedPulse b W S w Λ L F hi (fun i z => ξ i/z^3), Measurement d →
      R ≤ 1+ξ 0+ξ 2 →
      TimeBand (electricJoules d) (coefficient dc (ξ 0) (ξ 2)) η (1+ξ 0+ξ 2) A C) ∧
    ∀ e f : Space, ‖e‖ = 1 → ‖f‖ = 1 → |⟪e,f⟫| ≤ ρ →
      ∃ g, (g = e ∨ g = f) ∧
      ∀ ξ : Fin 6 → ℝ, (∀ i, 0 ≤ ξ i) →
      ∀ d : BalancedPulse b W S w Λ L F hi (fun i z => ξ i/z^3), ∀ r : Measurement d,
      R ≤ 1+ξ 0+ξ 2 →
      TimeBand (Sensor.measuredJoules d D g r)
        (Sensor.price D g (affine dc (ξ 0) (ξ 2))) η (1+ξ 0+ξ 2) A C := by
  intro D
  obtain ⟨m,i,_,_,u⟩ := quadrant_bounds r₀ p₀
  obtain ⟨n,j,l⟩ := Sensor.pair_floor r₀ p₀ a h
  obtain ⟨R,o,A,k,z⟩ := joint_timing dc (lt_min i j) p q
  refine ⟨R,o,A,k,lateBound (linearPrice b w Λ L) (min m n) η,?_,?_,?_⟩
  · unfold lateBound
    positivity
  · intro ξ v d r y
    exact (z ξ v d r y).1 ((mul_le_mul_of_nonneg_right (min_le_left ..)
      (sq_nonneg _)).trans (u _ (v 0) _ (v 2)).1)
  intro e f h₁ h₂ x
  obtain ⟨g,g₀,g₁⟩ := l e f h₁ h₂ x
  have t : ‖g‖ = 1 := g₀.elim (fun k => k ▸ h₁) (fun k => k ▸ h₂)
  refine ⟨g,g₀,?_⟩
  intro ξ v d r y
  exact (z ξ v d r y).2 D (Sensor.measurable_rim (d:=dc) δ)
    (Sensor.rim_inside dc δ) g t ((mul_le_mul_of_nonneg_right (min_le_right ..)
      (sq_nonneg _)).trans (g₁ _ (v 0) _ (v 2)))

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
