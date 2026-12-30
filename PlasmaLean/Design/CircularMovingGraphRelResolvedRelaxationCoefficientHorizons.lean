/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationVisiblePeak

/-! # Sharp timing on every window with a coefficient lower bound -/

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

/-- No rim or spanning assumption is needed when the measured
fourth-order coefficient has a fixed positive normalized lower bound. -/
theorem coefficient_horizons (i : 0 < C) (a : 0 < η) (b₀ : η < 1) (o : 0 < k) :
    ∃ N > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → N ≤ intensity α →
    ∀ dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), ∀ r : Measurement dc,
      (C * (intensity α)^2 ≤ coefficient d (α 0) (α 2) →
        Timed d.profile.data project α (electricJoules dc) (coefficient d (α 0) (α 2)) η k) ∧
      ∀ D : Set Space, MeasurableSet D → D ⊆ expand Λ v.W →
      ∀ e : Space, ‖e‖ = 1 →
      let H := Sensor.price D e (affine d (α 0) (α 2))
      C * (intensity α)^2 ≤ H →
        Timed d.profile.data (Sensor.probe D e) α (measuredJoules dc D e r) H η k := by
  let U := C/2
  have j := half_pos i
  let y := separation d U η k
  have y₀ : 0 < y := separation_pos d j b₀ o
  let ρ := min U (min (η*U/3) (y/3))
  have p : 0 < ρ := by unfold ρ U; positivity
  have q : ρ ≤ C/2 := min_le_left ..
  have s : 3*ρ ≤ η*U := by
    linarith only [show ρ ≤ η*U/3 from (min_le_right ..).trans (min_le_left ..)]
  have l : 3*ρ ≤ y := by
    linarith only [show ρ ≤ y/3 from (min_le_right ..).trans (min_le_right ..)]

  obtain ⟨N,n,w⟩ := uniform_energy d p
  refine ⟨max N (cap d (U/2) η),lt_of_lt_of_le n (le_max_left ..),?_⟩
  intro α f h dc r
  obtain ⟨r₁,r₂⟩ := max_le_iff.mp h
  have z := n.trans_le r₁
  constructor
  · intro t
    have g := w _ f r₁ _ r (total_readout d r f)
    exact g.above d (launch_visible d) electric_projection a b₀ j o f r₂
      (g.peak_floor d z q t) p s l
  intro D m sub e u H t
  have g := w _ f r₁ _ r (window_readout d r m sub u)
  have v := g.peak_floor d z q t
  have h₀ := visible_peak d (shares_pos f 0) (shares_pos f 2) (j.trans_le v)
  exact g.above d h₀ (probe_cap _ u) a b₀ j o f r₂ v p s l

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
