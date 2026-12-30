/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularSkewLaw

/-! # Uniform lower bounds across all measured runs with the same launch and sensor -/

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



/-- The two constants are fixed before the realized scattering rates,
stopping radius and solution. The radial observation parameter `F`
and the physical launch are held fixed. The common early interval in
the last line is chosen after the run, uniformly in direction. -/
theorem response_across_runs (r : Measurement dc) (p : ∀ i, 0 ≤ α i)
    (a : 0 < δ) :
    let D := Sensor.rim v w Λ δ
    ∃ m > (0:ℝ), ∃ c₁ > (0:ℝ), ∃ c₂ > (0:ℝ),
      ∀ {W' : Set Space} {L' : ℝ} {β' : Fin 6 → ℝ},
      (∀ i, 0 ≤ β' i) → ∀ d' : BalancedPulse b W' S w Λ L' F hi (fun i z => β' i/z^3),
      Measurement d' →
      let C := coefficient dc (β' 0) (β' 2)
      let B := affine dc (β' 0) (β' 2)
      let R := (1+β' 0+β' 2)^2
      CurrentSlope d'.evolution.J (current₀ d') B ∧
      C ∈ Icc (c₁*R) (c₂*R) ∧
      Tendsto (fun t => electricJoules d' t / t^4) (𝓝[>] 0) (𝓝 C) ∧
      (∀ e : Space, ‖e‖ = 1 → m ≤ Sensor.price D e B ∧
        Tendsto (fun t => Sensor.joules d' D e t / t^4) (𝓝[>] 0) (𝓝 (Sensor.price D e B))) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ e : Space, ‖e‖ = 1 → m/2*t^4 < Sensor.joules d' D e t := by
  intro D
  obtain ⟨m,k,j,_⟩ := Sensor.all_rates r p a
  obtain ⟨c₁,s,c₂,t,f⟩ := quadrant_bounds r p
  refine ⟨m,k,c₁,s,c₂,t,?_⟩
  intro W' L' β' h d' r' C B R
  have y : CurrentSlope d'.evolution.J (current₀ d') B := (slope_iff dc r' h).mpr rfl
  have u (e : Space) (n : ‖e‖ = 1) : m ≤ Sensor.price D e B := j e n _ (h 0) _ (h 2)
  refine ⟨y,f _ (h 0) _ (h 2),affine_quartic dc r' h,
    fun e n => ⟨u e n,Sensor.joules_quartic d' D e y⟩,?_⟩
  filter_upwards [Sensor.uniform_quartic d' D y (half_pos k),self_mem_nhdsWithin] with w o i e n
  apply (lt_div_iff₀ (pow_pos (show 0 < w from i) 4)).mp
  linarith only [u e n,(abs_lt.mp (o e n)).1]

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
