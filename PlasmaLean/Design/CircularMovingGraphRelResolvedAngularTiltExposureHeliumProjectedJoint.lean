/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumProjectedWindows

/-! # Contrasting time intervals on the same measured launch -/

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

namespace Helium

theorem simultaneous {m : ℝ → ℝ} {C γ R : ℝ}
    (h : Sensor.Polarized dc m C) (r₀ : Measurement dc) (p₀ : ∀ i, 0 ≤ α i)
    (p : 0 < ε) (j : Overlap dc r₀) (o : Off dc δ) (q : 0 < γ) (v₀ : 0 ≤ R)
    (U : Set Space) (k : ∀ e : Space, ‖e‖ = 1 → ¬ Tendsto (fun n : ℕ =>
      Real.exp (-freq 1950 * n) • Sensor.probe U e (packetWave dc (-(n:ℝ)))) atTop (𝓝 0)) :
    ∃ B > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), η ∈ Ioo (0:ℝ) 1 ∧
    ∃ a ∈ Ioc (0:ℝ) 1, ∀ ξ : Fin 6 → ℝ, (∀ i, 0 ≤ ξ i) → ξ 0 ≤ R → ξ 2 ≤ R →
    ∀ d' : BalancedPulse b W S w Λ L F hi (fun i t => ξ i / t^3), ∀ r : Measurement d',
      Windows dc r γ δ U η a B := by
  obtain ⟨B,i,f⟩ := sharp h r₀ p j q R
  obtain ⟨W,_,y⟩ := projected_duration dc q R U k
  obtain ⟨V,_,g⟩ := Sensor.cold_duration_uniform r₀ p₀ o q v₀
  refine ⟨max B (max W V),i.trans_le (le_max_left ..),?_⟩
  filter_upwards [f,y,g] with η l t z
  obtain ⟨a,u,x⟩ := l.2
  obtain ⟨c,b',n⟩ := z.2
  refine ⟨l.1,min a c,⟨lt_min u.1 b'.1,(min_le_left ..).trans u.2⟩,?_⟩

  intro ξ hp b₀ b₂ d' r
  have t₀ : 0 ≤ max 1 (ξ 1) := zero_le_one.trans (le_max_left ..)
  have h₀ : 0 ≤ pairClock ξ := t₀.trans (le_max_left ..)
  have s := div_le_div_of_nonneg_right (min_le_left a c) h₀
  have g₀ := div_le_div_of_nonneg_right (min_le_right a c) t₀
  obtain ⟨i₁,i₂⟩ := x ξ hp b₀ b₂ d' r
  refine ⟨⟨fun _ e => i₁.1 _ (Ioc_subset_Ioc_right s e),
    fun D m f l E a _ e => i₁.2 D m f l E a _ (Ioc_subset_Ioc_right s e)⟩,?_,?_,?_⟩
  · exact fun H T l j => (i₂ H T l j).trans
      (div_le_div_of_nonneg_right (le_max_left ..) h₀)
  · intro D m l b v E j H T p fit
    exact (t.2 ξ hp b₀ b₂ d' r D m l b v E j H T p fit).trans
      (div_le_div_of_nonneg_right ((le_max_left W V).trans (le_max_right ..)) h₀)
  intro D m l b E j
  obtain ⟨r₁,r₂⟩ := n ξ hp b₀ b₂ d' r D m l b E j
  exact ⟨fun _ e => r₁ _ (Ioc_subset_Ioc_right g₀ e),
    fun H T p fit => (r₂ H T p fit).trans
      (div_le_div_of_nonneg_right ((le_max_right W V).trans (le_max_right ..)) t₀)⟩

end Helium


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
