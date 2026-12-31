/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumPrediction

/-! # Uniform relative response and two-sided energy growth at all rates -/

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

open Onset.Relaxation Sensor
variable {m : ℝ → ℝ} {C : ℝ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : MaxwellGroup.State →L[ℝ] H} {Y : ℝ → ℝ} {G η : ℝ}
variable {β₀ : Fin 6 → ℝ}
    {d₀ : BalancedPulse b W S w Λ L F hi (fun i z => β₀ i/z^3)}


def Record (α : Fin 6 → ℝ) (Y Z : ℝ → ℝ) (r B η σ : ℝ) : Prop :=
  ∀ t ∈ Ioc (0:ℝ) σ,
    Y t / t^4 ∈ Icc (r * scale α t ^ 2) (B * scale α t ^ 2) ∧
    |Y t / t^4 - Z t| ≤ η * Z t

/-- The clock and absolute constants are fixed before all six rates, the
selection of a measured solution, and the readout. The relative precision
is arbitrary. Only the near-launch interval depends on it. -/
theorem relative (r₀ : Measurement d₀) (p₀ : ∀ i, 0 ≤ β₀ i) (h : Polarized d₀ m C)
    (o : 0 < δ) :
    ∃ r > (0:ℝ), ∃ B > (0:ℝ), ∀ η > (0:ℝ), ∃ σ ∈ Ioc (0:ℝ) 1,
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), Measurement d →
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      {P : MaxwellGroup.State →L[ℝ] H} {Y : ℝ → ℝ} {G : ℝ},
      Readout d₀ d P Y G → ReadsBand P (rim v w Λ δ) →
      Record α Y (prediction d₀ α P) r B η σ := by
  obtain ⟨r,p,B,i,σ,u,k⟩ := bounds r₀ p₀ h o
  refine ⟨r/2,half_pos p,2*B,by positivity,?_⟩
  intro η q
  let j := min η (1/2)
  have l : j ∈ Ioc (0:ℝ) (1/2) := ⟨lt_min q (by norm_num),min_le_right ..⟩
  obtain ⟨b,y,f⟩ := energy d₀ (mul_pos l.1 p)
  refine ⟨min σ b,⟨lt_min u.1 y.1,(min_le_left ..).trans u.2⟩,?_⟩
  intro α a d m H _ _ P Y G z e t ht
  exact record_bounds p.le i.le l (min_le_left ..) (sq_nonneg _)
    (k α a t (Ioc_subset_Ioc_right (min_le_left ..) ht) z.bound e)
    (f α a d m z t (Ioc_subset_Ioc_right (min_le_right ..) ht))

/-- Simultaneous in total energy and every unit component on every
measurable vessel window containing the given positive outer band. -/
def Law (d₀ : BalancedPulse b W S w Λ L F hi rate) : Prop :=
  ∀ δ > (0:ℝ), ∃ r > (0:ℝ), ∃ B > (0:ℝ), ∀ η > (0:ℝ), ∃ σ ∈ Ioc (0:ℝ) 1,
  ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
  ∀ d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), ∀ m : Measurement d,
    Record α (electricJoules d) (prediction d₀ α project) r B η σ ∧
    ∀ D : Set Space, MeasurableSet D → rim v w Λ δ ⊆ D → D ⊆ expand Λ v.W →
    ∀ e : Space, ‖e‖ = 1 →
      Record α (measuredJoules d D e m) (prediction d₀ α (Sensor.probe D e)) r B η σ

theorem law (r₀ : Measurement d₀) (p₀ : ∀ i, 0 ≤ β₀ i) (h : Polarized d₀ m C) :
    Law d₀ := by
  intro δ p
  obtain ⟨r,q,B,i,g⟩ := relative r₀ p₀ h p
  refine ⟨r,q,B,i,?_⟩
  intro η u
  obtain ⟨σ,l,k⟩ := g η u
  refine ⟨σ,l,?_⟩
  intro α a d y
  exact ⟨k α a d y (total_readout d₀ y a) (contains_total _),
    fun D b j m e n => k α a d y (window_readout d₀ y b m n) (contains_probe j n)⟩

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
