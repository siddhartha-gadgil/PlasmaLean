/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumInverse

/-! # Uniformly accurate inverse clocks at large active rate -/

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
namespace Spectrum

namespace Timing
open Onset.Relaxation Sensor
variable {α : Fin 6 → ℝ} {Y : ℝ → ℝ} {a c C r R σ η U E : ℝ}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : MaxwellGroup.State →L[ℝ] H} {G : ℝ}
  {d₀ : BalancedPulse b W S w Λ L F hi rate}
variable {j g : ℝ} {m : ℝ → ℝ}


/-- For any multiplicative error above one, all arrival times in both
channels are predicted using only the launch and the two active rates.
The other four rates, observation, and solution are chosen last. -/
def Sharp (d₀ : BalancedPulse b W S w Λ L F hi rate) : Prop :=
  ∀ δ > (0:ℝ), ∃ E₁ > (0:ℝ), ∀ a > (1:ℝ), ∀ U ≥ (1:ℝ),
  ∃ N ≥ (1:ℝ), ∃ E₀ > (0:ℝ), ∃ σ ∈ Ioc (0:ℝ) 1,
  ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → N ≤ intensity α →
  ∀ d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), ∀ m : Measurement d,
    Inverse d₀ α project (electricJoules d) a U E₀ E₁ σ ∧
    ∀ D : Set Space, MeasurableSet D → rim v w Λ δ ⊆ D → D ⊆ expand Λ v.W →
    ∀ e : Space, ‖e‖ = 1 →
      Inverse d₀ α (Sensor.probe D e) (measuredJoules d D e m) a U E₀ E₁ σ

theorem sharp (h : Polarized d₀ m C) : Sharp d₀ := by
  intro δ o
  obtain ⟨j,k,y,z⟩ := common_floor h o
  refine ⟨_,energyRate_pos (half_pos k),?_⟩
  intro a a₀ U u₀
  obtain ⟨b,r,g,w⟩ := common_rise h o a₀ (zero_le_one.trans u₀)
  have m : 1 < a^2 := by simpa using pow_lt_pow_left₀ a₀ zero_le_one (by norm_num : 2 ≠ 0)
  obtain ⟨η,i,l,u⟩ := choose_error (lt_min m (factor_gt d₀ r))
  obtain ⟨N,_,σ,q,f⟩ := uniform_stable d₀ k i.1
  refine ⟨max 1 (max N (a*U/σ)),le_max_left ..,_,
    jouleFloor_pos k q.1 (zero_lt_one.trans a₀),σ,q,?_⟩
  intro α p v d x
  obtain ⟨n,e⟩ := max_le_iff.mp v
  obtain ⟨e₁,e₂⟩ := max_le_iff.mp e
  have j₁ := total_readout d₀ x p
  have j₂ := launch_visible d₀
  refine ⟨inverse j₁ j₂ k y r g p n a₀ u₀ i l u (min_le_left ..)
    (min_le_right ..) q e₂ (f α p e₁ d x j₁ j₂ y),?_⟩
  intro D b z₀ x₀ E t
  have k₁ := window_readout d₀ x b x₀ t
  have k₂ := all_visible h o z₀ t
  have k₃ := z D z₀ E t
  exact inverse k₁ k₂ k k₃ r (w D z₀ E t) p n a₀ u₀ i l u
    (min_le_left ..) (min_le_right ..) q e₂ (f α p e₁ d x k₁ k₂ k₃)

end Timing

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
