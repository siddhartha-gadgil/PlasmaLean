/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationProfile

/-! # The field profile in simultaneous short-time and high-scattering limits -/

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

theorem uniform_error (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (h : 0 < δ) :
    ∃ σ ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), Measurement d →
    ∀ t ∈ Ioc (0:ℝ) σ,
      ‖velocity d t - profile d₀.profile.data (α 0*t) (α 2*t)‖ < δ := by
  obtain ⟨C,i,u⟩ := uniform_profile d₀
  obtain ⟨σ,p,k⟩ := u (δ/4) (by positivity)
  refine ⟨min σ (δ/4/C),⟨lt_min p.1 (by positivity),(min_le_left ..).trans p.2⟩,?_⟩
  intro α hp d r t ht
  have j := k α hp d r t (Ioc_subset_Ioc_right (min_le_left ..) ht)
  have f := (le_div_iff₀ i).mp (ht.2.trans (min_le_right ..))
  refine j.trans_lt ?_
  have m := mul_le_of_le_one_right (show 0 ≤ δ/4 by positivity)
    (min_le_left (1:ℝ) ((α 0+α 2)*t))
  linarith only [m,f,h]

variable {ι : Type} {u₀ : Filter ι} {t₀ : ι → ℝ} {ξ : ι → Fin 6 → ℝ}
    {d₀ : BalancedPulse b W S w Λ L F hi rate}
    {d' : ∀ n, BalancedPulse b W S w Λ L F hi (fun i z => ξ n i / z^3)}

theorem profile_limit (p : ∀ n i, 0 ≤ ξ n i) (r : ∀ n, Measurement (d' n))
    (h : Tendsto t₀ u₀ (𝓝[>] 0))
    (g : Tendsto (fun n => profile d₀.profile.data (ξ n 0*t₀ n) (ξ n 2*t₀ n)) u₀ (𝓝 A)) :
    Tendsto (fun n => velocity (d' n) (t₀ n)) u₀ (𝓝 A) := by
  apply Metric.tendsto_nhds.mpr
  intro ε z
  obtain ⟨σ,i,w⟩ := uniform_error d₀ (half_pos z)
  filter_upwards [h (Ioc_mem_nhdsGT i.1),Metric.tendsto_nhds.mp g _ (half_pos z)] with n a b
  have j := w (ξ n) (p n) (d' n) (r n) _ a
  rw [← dist_eq_norm] at j
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add j b).trans_eq (add_halves _))

theorem saturated_field (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (p : ∀ n i, 0 ≤ ξ n i) (r : ∀ n, Measurement (d' n))
    (h : Tendsto t₀ u₀ (𝓝[>] 0))
    (a : Tendsto (fun n => ξ n 0*t₀ n) u₀ atTop)
    (g : Tendsto (fun n => ξ n 2*t₀ n) u₀ atTop) :
    Tendsto (fun n => velocity (d' n) (t₀ n)) u₀ (𝓝 (current₀ d₀)) := by
  apply profile_limit (d₀:=d₀) p r h
  rw [← launch_current d₀]
  exact ((average_full d₀.profile.data 0).comp a).add ((average_full d₀.profile.data 2).comp g)

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
