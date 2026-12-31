/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltRefitLaw

/-! # Uniform refitting of physical electric meters with a live leading signal -/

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

namespace Refit

variable (d : BalancedPulse b W S w Λ L F hi rate)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : MaxwellGroup.State →L[ℝ] H}
variable {Y₀ : ℝ → ℝ} {H₀ η U k z₀ ρ C : ℝ}
open Sensor

theorem window_limit (r : Measurement dc) (p : ∀ i, 0 ≤ α i)
    (m : MeasurableSet D) (u : D ⊆ expand Λ v.W) (e : Space) :
    Tendsto (fun t => measuredJoules dc D e r t / t^4) (𝓝[>] 0)
      (𝓝 (Sensor.price D e (affine d (α 0) (α 2)))) := by
  apply (joules_quartic dc D e ((slope_iff d r p).mpr rfl)).congr'
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 10)] with t h
  rw [measured_eq dc _ _ r m u (Ioc_subset_Icc_self h)]

/-- The lower bound on the physical quartic coefficient is selected first.
The rate threshold then works simultaneously for all solutions, windows,
polarizations, and all positive prefix lengths up to ten seconds. -/
theorem coefficients (i : 0 < C) (a : 0 < η) (a' : η < 1) (o : 0 < k) :
    ∃ N > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → N ≤ intensity α →
    ∀ dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), ∀ r : Measurement dc,
      (C * (intensity α)^2 ≤ coefficient d (α 0) (α 2) →
        Law d.profile.data project α (electricJoules dc) (coefficient d (α 0) (α 2)) η k) ∧
      ∀ D : Set Space, MeasurableSet D → D ⊆ expand Λ v.W →
      ∀ e : Space, ‖e‖ = 1 →
      let H := Sensor.price D e (affine d (α 0) (α 2))
      C * (intensity α)^2 ≤ H →
        Law d.profile.data (Sensor.probe D e) α (measuredJoules dc D e r) H η k := by
  let U := C / 2
  have j : 0 < U := half_pos i
  let y := separation d U (expanded η) k
  have y₀ : 0 < y := separation_pos d j (expand_mem a a').2 o
  let ρ := min (U/2) (min k (min (k*U/2) (y/3)))
  have p : 0 < ρ := by unfold ρ; positivity
  have v : ρ < U := lt_of_le_of_lt (min_le_left ..) (half_lt_self j)
  have h : ρ ≤ k := (min_le_right ..).trans (min_le_left ..)
  have m : ρ ≤ min (k*U/2) (y/3) := (min_le_right ..).trans (min_le_right ..)
  have l : 2*ρ ≤ k*U := by linarith only [(le_min_iff.mp m).1]
  have g : 3*ρ ≤ y := by linarith only [(le_min_iff.mp m).2]
  obtain ⟨A,u,x⟩ := coefficient_horizons d i a a' o
  obtain ⟨B,z,w₀⟩ := uniform_energy d p
  refine ⟨max A (max B (cap d (U/2) (expanded η))),u.trans_le (le_max_left ..),?_⟩
  intro α f n dc r
  obtain ⟨j₁,j₂⟩ := max_le_iff.mp n
  obtain ⟨j₃,j₄⟩ := max_le_iff.mp j₂
  have q := z.trans_le j₃
  obtain ⟨x₁,x₂⟩ := x _ f j₁ _ r
  constructor
  · intro t
    have e := total_readout d r f
    have k₀ := w₀ _ f j₃ _ r e
    exact from_estimate d a a' j o (launch_visible d) f e (k₀.peak_floor d q v.le t)
      j₄ p v h l g k₀ (affine_quartic d r f) (x₁ t)
  intro D m sub e u H t
  have e₀ := window_readout d r m sub u
  have k₀ := w₀ _ f j₃ _ r e₀
  have w := k₀.peak_floor d q v.le t
  have h₀ := visible_peak d (shares_pos f 0) (shares_pos f 2) (j.trans_le w)
  exact from_estimate d a a' j o h₀ f e₀ w j₄ p v h l g k₀
    (window_limit d r f m sub e) (x₂ D m sub e u t)

end Refit
end Relaxation
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
