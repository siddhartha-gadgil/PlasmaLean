/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationTimed

/-! # Sharp exposure times uniformly over mixtures, observation windows and directions -/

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


variable {a : Preparation} {Z : Zone a c 1} {q R G : ℝ} {Ω : Set Space} {Y : Data}
  (l : SpatialLaunch Z q R G K Ω Y)
  {i : Fin 6}

namespace Relaxation

variable (d : BalancedPulse b W S w Λ L F hi rate)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : MaxwellGroup.State →L[ℝ] H}
variable {x₁ x₂ : ℝ}
variable {η z : ℝ}
variable {m : ℝ → ℝ} {C j k U : ℝ}
open Sensor

/-- For arbitrarily small exposure error, one threshold works at all
mixtures, in all directions and on all windows containing the fixed rim.
No upper bound on any of the other four scattering strengths is needed. -/
theorem all_horizons (h : Polarized d m C) (o : 0 < δ)
    (a : 0 < η) (b₀ : η < 1) {ε₀ : ℝ} (u : 0 < ε₀) :
    ∃ N > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → N ≤ intensity α →
    ∀ dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), ∀ r : Measurement dc,
      AllTimed d r δ η ε₀ := by
  obtain ⟨j,i,y,f⟩ := common_floor h o
  let U := energyRate (j/2)
  have k : 0 < U := energyRate_pos (half_pos i)
  have v := cap_pos d k b₀
  obtain ⟨B,g,z⟩ := uniform_drop d h o (half_pos u) v.le
  let ρ := min (η*U) B / 3
  have p : 0 < ρ := by unfold ρ; positivity
  have x : 3*ρ ≤ η*U := by unfold ρ; linarith only [min_le_left (η*U) B]
  have l : 3*ρ ≤ B := by unfold ρ; linarith only [min_le_right (η*U) B]
  obtain ⟨N,n,w⟩ := uniform_energy d p
  refine ⟨max N (cap d U η),lt_of_lt_of_le n (le_max_left ..),?_⟩
  intro α q b₁ dc r
  obtain ⟨r₁,r₂⟩ := max_le_iff.mp b₁
  have t := shares_pos q 0
  have s := shares_pos q 2
  have e := shares_sum (v.trans_le r₂)
  obtain ⟨c,c'⟩ := z _ _ t s e

  rw [show ε₀ = 2*(ε₀/2) by ring]
  constructor
  · exact (w _ q r₁ _ r (total_readout d r q)).timed d (launch_visible d) electric_projection
      a b₀ k (half_pos u) q r₂ (floor_peak d (launch_visible d) i y t s e) c p x l
  intro D m₀ sub inside E n₀
  have b₂ := all_visible h o sub n₀
  exact (w _ q r₁ _ r (window_readout d r m₀ inside n₀)).timed d b₂ (probe_cap _ n₀)
    a b₀ k (half_pos u) q r₂ (floor_peak d b₂ i (f D sub E n₀) t s e) (c' D sub E n₀) p x l

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
