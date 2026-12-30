/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationReadout

/-! # Uniform approximation of electric energy at every positive pulse time -/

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

structure Estimate (d : BalancedPulse b W S w Λ L F hi rate)
    (α : Fin 6 → ℝ) (P : MaxwellGroup.State →L[ℝ] H) (Y : ℝ → ℝ) (M δ : ℝ) : Prop where
  launch : |M / (intensity α)^2 - peak d.profile.data P (shares α 0) (shares α 2)| ≤ δ
  pulse : ∀ t ∈ Ioc (0:ℝ) 10,
    |Y t / ((intensity α)^2*t^4) -
      curve d.profile.data P (shares α 0) (shares α 2) (intensity α*t)| ≤ δ

/-- The threshold on the summed rate is fixed before choosing either
kind of meter, the other four strengths, a solution or a time. -/
theorem uniform_energy (g : 0 < δ) :
    ∃ N > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → N ≤ intensity α →
    ∀ dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), Measurement dc →
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      {P : MaxwellGroup.State →L[ℝ] H} {Y : ℝ → ℝ} {M : ℝ},
      Readout d dc P Y M → Estimate d α P Y M δ := by
  obtain ⟨ε,u,e⟩ := energy_close g (ceiling_pos d)
  obtain ⟨A,a,h⟩ := uniform_secant d u
  obtain ⟨B,_,j⟩ := uniform_slope d u
  refine ⟨max A B,lt_of_lt_of_le a (le_max_left ..),?_⟩
  intro α p y dc r H w₁ w₂ P Y M l
  obtain ⟨i,k⟩ := max_le_iff.mp y
  have o := a.trans_le i

  have aux (V U : MaxwellGroup.State) (b : ‖U‖ ≤ ceiling d) (g : ‖V-U‖ ≤ ε) :
      |energyRate ‖P V‖ - energyRate ‖P U‖| ≤ δ := by
    apply e _ _ (norm_nonneg _) (norm_nonneg _) ((contraction l.bound _).trans b)
    refine (abs_norm_sub_norm_le ..).trans ?_
    rw [← map_sub]
    exact (contraction l.bound _).trans g
  constructor
  · rw [l.normalized d o,peak]
    exact aux _ _ (tangent_le d p o) (j _ k)
  intro t m
  rw [l.scaled d o m,curve]
  exact aux _ _ (secant_le d p o (mul_pos o m.1)) (h _ p i _ r _ m)

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
