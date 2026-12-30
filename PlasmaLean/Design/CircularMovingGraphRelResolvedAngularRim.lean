/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularPositive
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularReadingBounds
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularReadingUniform

/-! # Strict directional response on every positive outer fraction band -/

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



def rim (v : Device τ β) (w Λ δ : ℝ) :=
  fraction w (expand Λ (outsideRegion v)) ⁻¹' Ioc (0:ℝ) δ

include d in
theorem measurable_rim (δ : ℝ) : MeasurableSet (rim v w Λ δ) := by
  obtain ⟨_,_,h⟩ := plane_region v d.length
  exact measurableSet_Ioc.preimage (smooth_fraction h d.width).continuous.measurable

theorem probe_strict (r : Measurement dc) (p : ∀ i, 0 ≤ α i)
    (a : 0 < δ) (n : ‖e‖ = 1) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    probe (rim v w Λ δ) e (affine dc s t) ≠ 0 :=
  probe_nonzero _ e (measurable_rim (d:=dc) δ) (cold_positive r p hs ht n a)

theorem bounded_rates (r : Measurement dc) (p : ∀ i, 0 ≤ α i)
    (a : 0 < δ) {R : ℝ} (l : 0 ≤ R) :
    ∃ m > (0:ℝ), ∀ (e : Space), ‖e‖ = 1 → ∀ s ∈ Icc (0:ℝ) R, ∀ t ∈ Icc (0:ℝ) R,
      m ≤ price (rim v w Λ δ) e (affine dc s t) :=
  minimum dc _ l fun e i _ hs _ ht => probe_strict e r p a i hs ht

theorem rim_quartic (r : Measurement dc) (p : ∀ i, 0 ≤ α i)
    (a : 0 < δ) (n : ‖e‖ = 1) :
    let C := price (rim v w Λ δ) e (affine dc (α 0) (α 2))
    0 < C ∧ Tendsto (fun t => joules dc (rim v w Λ δ) e t / t^4) (𝓝[>] 0) (𝓝 C) :=
  ⟨price_pos _ _ (probe_strict e r p a n (p 0) (p 2)),
    joules_quartic dc _ _ ((slope_iff dc r p).mpr rfl)⟩

end Sensor

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
