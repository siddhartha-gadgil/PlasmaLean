/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularPrice
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularPlanePositive

/-! # Unconditional positive electric response for the matched finite device -/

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

open LaunchStress

variable (d : BalancedPulse b W S w Λ L F hi rate)


variable {η κ : ℝ} {h g : ℝ → ℝ}



/-- No exceptional nonnegative pair remains, including the origin.
The trial rates may differ from the rates in the given measurement. -/
theorem affine_nonzero (r : Measurement dc) (p : ∀ i, 0 ≤ α i)
    (hs : 0 ≤ s) (ht : 0 ≤ t) : affine dc s t ≠ 0 := by
  intro g
  apply cold_positive r p hs ht (Layer.unit_axis 0) one_pos
  filter_upwards [Lp.coeFn_zero Fiber 2 (volume : Measure Space)] with z h m
  exact m.2 (by rw [g,h,Pi.zero_apply,map_zero,inner_zero_right])

theorem quadrant_bounds (r : Measurement dc) (p : ∀ i, 0 ≤ α i) :
    ∃ m > (0:ℝ), ∃ C > (0:ℝ), ∀ s ≥ (0:ℝ), ∀ t ≥ (0:ℝ),
      coefficient dc s t ∈ Icc (m*(1+s+t)^2) (C*(1+s+t)^2) :=
  coefficient_growth dc fun _ i _ j => affine_nonzero r p i j

/-- The full electric energy in joules has a strictly positive quartic
coefficient. This holds for each measured ten-second solution, with no
large-device limit or extra lower cutoff for any angular rate. -/
theorem positive_quartic (r : Measurement dc) (p : ∀ i, 0 ≤ α i) :
    let C := coefficient dc (α 0) (α 2)
    0 < C ∧ Tendsto (fun t => electricJoules dc t / t^4) (𝓝[>] 0) (𝓝 C) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, C/2*t^4 < electricJoules dc t := by
  intro C
  have h := affine_quartic dc r p
  have k : 0 < C := coefficient_pos dc (affine_nonzero r p (p 0) (p 2))
  refine ⟨k,h,?_⟩
  filter_upwards [h.eventually (eventually_gt_nhds (half_lt_self k)),self_mem_nhdsWithin]
    with t a m
  exact (lt_div_iff₀ (pow_pos (show 0 < t from m) 4)).mp a

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
