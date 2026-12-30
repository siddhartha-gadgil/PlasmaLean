/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularRim

/-! # A single positive early-time electric lower bound for all unit directions -/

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


namespace Sensor

variable (D : Set Space) (e : Space)



/-- The lower bound for the coefficient holds simultaneously on a whole
rectangle of rates. The short-time interval for the selected evolution
is uniform over all unit directions. -/
theorem simultaneous (r : Measurement dc) (p : ∀ i, 0 ≤ α i)
    (a : 0 < δ) {R : ℝ} (l : α 0 ≤ R) (j : α 2 ≤ R) :
    let D := rim v w Λ δ
    ∃ m > (0:ℝ), (∀ e : Space, ‖e‖ = 1 → ∀ s ∈ Icc (0:ℝ) R, ∀ t ∈ Icc (0:ℝ) R,
      m ≤ price D e (affine dc s t)) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ e : Space, ‖e‖ = 1 → m/2*t^4 < joules dc D e t := by
  intro D
  obtain ⟨m,b,c⟩ := bounded_rates r p a ((p 0).trans l)
  refine ⟨m,b,c,?_⟩
  have h := uniform_quartic dc D ((slope_iff dc r p).mpr rfl) (half_pos b)
  filter_upwards [h,self_mem_nhdsWithin] with t y k e n
  apply (lt_div_iff₀ (pow_pos (show 0 < t from k) 4)).mp
  have u : m ≤ price D e (affine dc (α 0) (α 2)) := c e n _ ⟨p 0,l⟩ _ ⟨p 2,j⟩
  linarith only [u,(abs_lt.mp (y e n)).1]

end Sensor

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
