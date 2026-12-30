/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationWindow

/-! # Common observation floor and the relative field error through the transition -/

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

open Sensor
variable {m : ℝ → ℝ} {C : ℝ}

theorem common_floor (h : Polarized d m C) (a : 0 < δ) :
    ∃ j > (0:ℝ), Sees d project j ∧
      ∀ D, rim v w Λ δ ⊆ D → ∀ e : Space, ‖e‖ = 1 → Sees d (Sensor.probe D e) j := by
  have f (i : Fin 6) (r : i = 0 ∨ i = 2) :
      ∃ j > (0:ℝ), ∀ e : Space, ‖e‖ = 1 →
        j ≤ ‖Sensor.probe (rim v w Λ δ) e (average d.profile.data i 1)‖ :=
    norm_floor _ _ fun _ n =>
      (average_bright d (all_visible h a Subset.rfl n) r zero_lt_one).nonzero
  obtain ⟨j,b,k⟩ := f 0 (.inl rfl)
  obtain ⟨l,c,y⟩ := f 2 (.inr rfl)
  have g (D) (sub : rim v w Λ δ ⊆ D) (e : Space) (n : ‖e‖ = 1) :
      Sees d (Sensor.probe D e) (min j l) := by
    intro i r
    refine le_trans ?_ (probe_mono sub e _)
    rcases r with rfl|rfl
    · exact (min_le_left ..).trans (k e n)
    exact (min_le_right ..).trans (y e n)
  refine ⟨_,lt_min b c,?_,g⟩
  intro i r
  have z := g _ Subset.rfl _ (Layer.unit_axis 0) i r
  rw [← probe_project] at z
  exact z.trans (contraction (probe_cap _ (Layer.unit_axis 0)) _)

/-- Uniformity both before and after the inverse-rate time scale. -/
theorem relative_profile (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (p : 0 < δ) :
    ∃ N > (0:ℝ), ∃ σ ∈ Ioc (0:ℝ) 1,
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → N ≤ α 0+α 2 →
    ∀ d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), Measurement d →
    ∀ t ∈ Ioc (0:ℝ) σ,
      ‖velocity d t - profile d₀.profile.data (α 0*t) (α 2*t)‖ ≤
        δ * min 1 ((α 0+α 2)*t) := by
  obtain ⟨K,k,g⟩ := uniform_profile d₀
  obtain ⟨σ,y,f⟩ := g _ (half_pos p)
  refine ⟨K/(δ/2),by positivity,min σ ((δ/2)/K),
    ⟨lt_min y.1 (by positivity),(min_le_left ..).trans y.2⟩,?_⟩
  intro α a h d r t ht
  have z := f α a d r t (Ioc_subset_Ioc_right (min_le_left ..) ht)
  have u : K*t ≤ δ/2 * min 1 ((α 0+α 2)*t) := by
    rw [mul_min_of_nonneg _ _ (half_pos p).le,mul_one,← mul_assoc]
    exact le_min (by rw [mul_comm];exact (le_div_iff₀ k).mp (ht.2.trans (min_le_right ..)))
      (mul_le_mul_of_nonneg_right ((div_le_iff₀' (half_pos p)).mp h) ht.1.le)
  linarith only [z,u]

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
