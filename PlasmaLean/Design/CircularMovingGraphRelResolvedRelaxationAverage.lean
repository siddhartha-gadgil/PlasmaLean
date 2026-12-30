/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationLaunch

/-! # The averaged deficit profile for a single species -/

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

/-- This time average uses only the matched launch and the scaled scattering time. -/
def average (_l : SpatialLaunch Z q R G K Ω Y) (i : Fin 6) (s : ℝ) :=
  ∫ z in (0:ℝ)..1, response _l i (s*z)

include l

theorem response_bound (i : Fin 6) :
    ∃ C : ℝ, ∀ s ≥ (0:ℝ), ‖response l i s‖ ≤ C := by
  let b := envelope Z q Y
  refine ⟨Angular.size b * Real.sqrt (flowCost (charges q) R),?_⟩
  intro s hs
  apply current_cost
  have h := lost_mem l i hs
  refine ⟨h,ENNReal.toReal_mono (envelope_memLp l 2).eLpNorm_lt_top.ne ?_⟩
  apply eLpNorm_mono h.aestronglyMeasurable
  intro z
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (envelope_nonneg ..)]
  exact dominates (fun _ h => lost_bound hs h) z

theorem interval (i : Fin 6) (p : 0 ≤ s) (h : 0 ≤ t) :
    IntervalIntegrable (fun z => response l i (s*z)) volume 0 t := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le h]
  exact (continuous l i).comp (continuous_const.mul continuous_id').continuousOn
    (fun _ h => mul_nonneg p h.1)

theorem average_limit (i : Fin 6) {u : Filter ℝ} [u.IsCountablyGenerated]
    (p : ∀ᶠ s : ℝ in u, 0 ≤ s) {f : ℝ → MaxwellGroup.State}
    (k : ∀ z ∈ Ioc (0:ℝ) 1, Tendsto (fun s => response l i (s*z)) u (𝓝 (f z))) :
    Tendsto (average l i) u (𝓝 (∫ z in (0:ℝ)..1, f z)) := by
  obtain ⟨C,g⟩ := response_bound l i
  unfold average
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => C) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [p] with s hs
    rw [uIoc_of_le zero_le_one]
    exact (interval l i hs zero_le_one).aestronglyMeasurable
  · filter_upwards [p] with s hs
    rw [uIoc_of_le zero_le_one]
    exact Eventually.of_forall fun _ hz => g _ (mul_nonneg hs hz.1.le)
  · rw [uIoc_of_le zero_le_one]
    exact Eventually.of_forall k

theorem average_cont (i : Fin 6) : ContinuousOn (average l i) (Ici 0) := by
  intro s hs
  apply average_limit l i self_mem_nhdsWithin (f:=fun z => response l i (s*z))
  intro z hz
  have m : 0 ≤ s := hs
  apply (continuous l i _ (mul_nonneg m hz.1.le)).tendsto.comp
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨(continuous_id'.mul continuous_const).continuousWithinAt,?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact mul_nonneg ht hz.1.le

theorem average_zero (i : Fin 6) : average l i 0 = 0 := by
  simp [average,response_zero]

theorem average_full (i : Fin 6) :
    Tendsto (average l i) atTop (𝓝 (share l i)) := by
  have h := average_limit l i (eventually_ge_atTop _) (f:=fun _ => share l i)
    (fun z hz => (saturation l i).comp (tendsto_id.atTop_mul_const hz.1))
  simpa using h

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
