/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularMeterSI

/-! # The SI electric field obeys the directional quartic law simultaneously in every direction -/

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



theorem early_rim_identity (r : Measurement d) (δ : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ e : Space,
      measuredJoules d (rim v w Λ δ) e r t = joules d (rim v w Λ δ) e t := by
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 10)] with t i e
  exact measured_eq d _ e r (measurable_rim (d:=d) _) (rim_inside d _) (Ioc_subset_Icc_self i)

theorem measured_quartic (r : Measurement dc) (p : ∀ i, 0 ≤ α i)
    (a : 0 < δ) (n : ‖e‖ = 1) :
    let D := rim v w Λ δ
    let C := price D e (affine dc (α 0) (α 2))
    0 < C ∧ Tendsto (fun t => measuredJoules dc D e r t / t^4) (𝓝[>] 0) (𝓝 C) := by
  obtain ⟨i,k⟩ := rim_quartic e r p a n
  refine ⟨i,k.congr' ?_⟩
  filter_upwards [early_rim_identity dc r δ] with t h
  rw [h e]

theorem measured_floor (r : Measurement dc) (p : ∀ i, 0 ≤ α i)
    (a : 0 < δ) :
    let D := rim v w Λ δ
    ∃ m > (0:ℝ), (∀ e : Space, ‖e‖ = 1 → ∀ s ≥ (0:ℝ), ∀ t ≥ (0:ℝ),
      m ≤ price D e (affine dc s t)) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ e : Space, ‖e‖ = 1 → m/2*t^4 < measuredJoules dc D e r t := by
  obtain ⟨m,i,k,j⟩ := all_rates r p a
  refine ⟨m,i,k,?_⟩
  filter_upwards [early_rim_identity dc r δ,j] with t l h e n
  rw [l e]
  exact h e n

end Sensor

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
