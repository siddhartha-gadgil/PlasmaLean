/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceMeasure

/-! # Sharp electric duration for every polarization at once -/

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
open Real Forms Contract

variable {R : ℝ}

/-- A launch fixes the constants for the total energy and for every
measurable window covering the specified rim inside the vessel. Neither
the direction nor the window needs to be fixed before the rates. -/
def Synchronized (d₀ : BalancedPulse b W S w Λ L F hi rate) : Prop :=
  ∀ δ > (0:ℝ), ∀ η ∈ Ioo (0:ℝ) 1,
  ∃ R > (0:ℝ), ∃ A ∈ Ioc (0:ℝ) 1, ∃ C > (0:ℝ),
  ∀ ξ : Fin 6 → ℝ, (∀ i, 0 ≤ ξ i) →
  ∀ d : BalancedPulse b W S w Λ L F hi (fun i z => ξ i/z^3), ∀ r : Measurement d,
  R ≤ 1+ξ 0+ξ 2 →
  let k := 1+ξ 0+ξ 2
  TimeBand (electricJoules d) (coefficient d₀ (ξ 0) (ξ 2)) η k A C ∧
  ∀ D : Set Space, MeasurableSet D → rim v w Λ δ ⊆ D → D ⊆ expand Λ v.W →
    ∀ e : Space, ‖e‖ = 1 →
    TimeBand (measuredJoules d D e r) (price D e (affine d₀ (ξ 0) (ξ 2))) η k A C

theorem SharpSpan.timing (s : SharpSpan v) (o : Rolling (outsideRegion v) R)
    (thin : w/Λ < R) (r₀ : Measurement dc) (p₀ : ∀ i, 0 ≤ α i) : Synchronized dc := by
  intro δ a η h
  obtain ⟨m,i,_,_,u⟩ := quadrant_bounds r₀ p₀
  obtain ⟨n,j,l⟩ := s.envelope o thin r₀ p₀ a
  obtain ⟨R,o,A,k,z⟩ := joint_timing dc (lt_min i j) h.1 h.2
  refine ⟨R,o,A,k,lateBound (linearPrice b w Λ L) (min m n) η,?_,?_⟩
  · unfold lateBound
    positivity
  intro ξ p d r y t
  have b := z ξ p d r y
  refine ⟨b.1 ((mul_le_mul_of_nonneg_right (min_le_left ..)
    (sq_nonneg _)).trans (u _ (p 0) _ (p 2)).1),?_⟩
  intro D h₁ sub h₂ e g
  exact b.2 D h₁ h₂ e g ((mul_le_mul_of_nonneg_right (min_le_right ..)
    (sq_nonneg _)).trans (l D sub e g _ (p 0) _ (p 2)))

/-- In particular, all directional meters on the chosen rim have the
same guaranteed interval and the same upper bound on every accurate time. -/
theorem Synchronized.rim_band (h : Synchronized d) (a : 0 < δ)
    {η : ℝ} (i : η ∈ Ioo (0:ℝ) 1) :
    let D := rim v w Λ δ
    ∃ R > (0:ℝ), ∃ A ∈ Ioc (0:ℝ) 1, ∃ C > (0:ℝ),
    ∀ ξ : Fin 6 → ℝ, (∀ i, 0 ≤ ξ i) →
    ∀ q : BalancedPulse b W S w Λ L F hi (fun i z => ξ i/z^3), ∀ r : Measurement q,
    R ≤ 1+ξ 0+ξ 2 →
    let k := 1+ξ 0+ξ 2
    TimeBand (electricJoules q) (coefficient d (ξ 0) (ξ 2)) η k A C ∧
    ∀ e : Space, ‖e‖ = 1 →
      TimeBand (measuredJoules q D e r) (price D e (affine d (ξ 0) (ξ 2))) η k A C := by
  intro D
  obtain ⟨R,p,A,m,C,n,c⟩ := h δ a η i
  refine ⟨R,p,A,m,C,n,?_⟩
  intro ξ s q r hs k
  obtain ⟨u,v⟩ := c ξ s q r hs
  exact ⟨u,v D (measurable_rim (d:=d) δ) Subset.rfl (rim_inside d δ)⟩

end Sensor
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
