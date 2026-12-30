/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumPatch

/-! # A thin mandatory rim changes the regional coefficient by arbitrarily little -/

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


namespace Tritium
open _root_.PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Relaxation Conduction.Transit.Heat Sample Transport Rel.Average
open Rel.Transfer Rel.Kernel.Local.Reaction
variable {a h g : Space → ℝ} {i : Fin 6}

variable {β' : Fin 6 → ℝ} {dd : BalancedPulse b W S w Λ L F hi (fun i z => β' i/z^3)}
  {r : Measurement dc} {r' : Measurement dd} {U : Set Space} {H : Species.Phase → ℝ}

variable {G G' : Space → Space → ℝ} {C R : ℝ}

variable {σ : ℝ}

variable {θ : ℝ → Fin 6 → ℝ}
    {device : ∀ t : ℝ, BalancedPulse b W S w Λ L F hi (fun i z => θ t i/z^3)}

open Sensor
variable {E : Space}

theorem projected_square (E : Space) (U : Set Space) (A : MaxwellGroup.State) :
    ‖Sensor.probe U E A‖^2 = ∫ z in U, (polar E A z)^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [probe_ae U E A,ae_restrict_of_ae (polar_ae E A)] with z j k
  rw [j,k,Real.inner_apply,sq]
  rfl

theorem projected_mono (j : U ⊆ D) (E : Space) (A : MaxwellGroup.State) :
    ‖Sensor.probe U E A‖ ≤ ‖Sensor.probe D E A‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [projected_square,projected_square]
  exact integral_mono_measure (Measure.restrict_mono_set _ j) (ae_of_all _ fun _ => sq_nonneg _)
    (Lp.memLp _).integrable_sq.integrableOn

theorem shrink (d : BalancedPulse b W S w Λ L F hi rate)
    (u : MeasurableSet U) (E : Space) (A : MaxwellGroup.State) :
    Tendsto (fun δ => ‖Sensor.probe (U ∪ rim v w Λ δ) E A‖)
      (𝓝[>] 0) (𝓝 ‖Sensor.probe U E A‖) := by
  let G := fun z => (polar E A z)^2
  have m : Integrable G := (Lp.memLp _).integrable_sq
  have e : ∀ δ : ℝ, MeasurableSet (U ∪ rim v w Λ δ) :=
    fun δ => u.union (measurable_rim (d:=d) δ)
  have k : Tendsto (fun δ => ∫ z, (U ∪ rim v w Λ δ).indicator G z)
      (𝓝[>] 0) (𝓝 (∫ z, U.indicator G z)) := by
    refine tendsto_integral_filter_of_dominated_convergence G
      (Eventually.of_forall fun δ => (m.indicator (e δ)).aestronglyMeasurable)
      (Eventually.of_forall fun δ => ?_) m ?_
    · filter_upwards with z
      by_cases p : z ∈ U ∪ rim v w Λ δ
      · rw [indicator_of_mem p,Real.norm_of_nonneg (show 0 ≤ G z from sq_nonneg _)]
      rw [indicator_of_notMem p,norm_zero]
      exact sq_nonneg _
    filter_upwards with z
    refine tendsto_const_nhds.congr' ?_
    have j : ∀ᶠ δ in 𝓝[>] (0:ℝ), z ∉ rim v w Λ δ := by
      let c := fraction w (expand Λ (outsideRegion v)) z
      by_cases h : 0 < c
      · filter_upwards [Ioo_mem_nhdsGT h] with δ p
        exact fun b => p.2.not_ge b.2
      exact Eventually.of_forall fun _ b => h b.1
    filter_upwards [j] with δ h
    simp only [Set.indicator,mem_union,h,or_false]
  have h : Tendsto (fun δ => ‖Sensor.probe (U ∪ rim v w Λ δ) E A‖^2)
      (𝓝[>] 0) (𝓝 (‖Sensor.probe U E A‖^2)) := by
    simp only [integral_indicator (e _),integral_indicator u] at k
    simp only [projected_square]
    exact k
  simpa only [Real.sqrt_sq (norm_nonneg _)] using h.sqrt

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
