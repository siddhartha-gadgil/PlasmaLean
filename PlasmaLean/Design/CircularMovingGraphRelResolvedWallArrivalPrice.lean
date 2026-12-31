/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallArrivalEnergy

/-! # Price the first visit, including tangencies and records born on target -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Interval
namespace WallArrival
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open Orbit.Magnetic
open Rel.Collision (H H_pos H_sq H_lipschitz timelike)

variable {W D : Set Space} {y : SI.System W} {i : Fin 4}
    {m r α M P : ℝ} {p q x : Space} {χ : Space → ℝ}

open TopologicalSpace Bath.Burn.Retain
variable {U : Set Space} {Q : Measure Book} {t : ℝ}

theorem first_integrable (q : Process D y i Q) (o : IsClosed U) :
    Integrable (firstEnergy i U) Q := by
  have := q.finite
  refine Integrable.of_bound (measurable_firstEnergy q o).aestronglyMeasurable
    (Fusion.keV * (y.u i).R) ((energy_le q o).mono fun z h => ?_)
  rwa [Real.norm_of_nonneg (joules_nonneg _ _ _)]

theorem per_record (q : Process D y i Q) (o : IsClosed U)
    {A : ℝ} (a : 0 ≤ A) (m : ∀ᵐ z ∂Q, firstEnergy i U z ≤ A) :
    (∫ z, firstEnergy i U z ∂Q) ≤ A * WallDiffusion.arrivals Q U := by
  have := q.finite
  have sub : visitors U ⊆ {z | ∃ t ∈ I, particlePosition z t ∈ U} := by
    rintro z ⟨t, h, _, e⟩
    exact ⟨t, h, e⟩
  have v := visitors_meas q o
  have h := integral_mono_ae (first_integrable q o)
    ((integrable_const A).indicator₀ v) (show ∀ᵐ z ∂Q,
      firstEnergy i U z ≤ (visitors U).indicator (fun _ => A) z from by
        filter_upwards [m] with z e
        by_cases j : z ∈ visitors U
        · rwa [indicator_of_mem j]
        simp [firstEnergy, j])
  rw [integral_indicator₀ v, setIntegral_const, smul_eq_mul, mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_left (measureReal_mono sub) a)

theorem joules (q : Process D y i Q) (o : IsClosed U) (a : 0 ≤ (y.u i).R) :
    (∫ z, firstEnergy i U z ∂Q) ≤ Fusion.keV * (y.u i).R * WallDiffusion.arrivals Q U :=
  per_record q o (mul_nonneg (by norm_num [Fusion.keV]) a) (energy_le q o)

end WallArrival
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
