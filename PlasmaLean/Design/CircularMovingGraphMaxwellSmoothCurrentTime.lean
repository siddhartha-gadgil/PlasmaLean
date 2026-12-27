/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothCurrent
public import PlasmaLean.Design.CircularMovingGraphWaveZoneFrozen
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Analysis.Convex.TotallyBounded
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-! # Strong convergence of local currents over finite time intervals -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate ContDiff



open Metric
open scoped ENNReal



namespace Current

variable (a : Space) (R C : ℝ)


variable {X : Type*} [MeasurableSpace X] {σ : Measure X} [IsFiniteMeasure σ]

theorem time_limit {U : ℕ → X → Current} {j : X → Space → Fiber}
    (m : ∀ n, AEStronglyMeasurable (U n) σ)
    (h : ∀ n, ∀ᵐ t ∂σ, ∀ᵐ x, x ∈ ball a R → ‖U n t x‖ ≤ C)
    (l : ∀ᵐ t ∂σ, ∀ᵐ x, x ∈ ball a R → Tendsto (fun n => U n t x) atTop (𝓝 (j t x))) :
    ∃ V : X → State, Integrable V σ ∧
      (∀ᵐ t ∂σ, ⇑(V t) =ᵐ[volume] (ball a R).indicator (j t)) ∧
      (∀ n, Integrable (fun t => ‖state a R C (U n t) - V t‖) σ) ∧
      Tendsto (fun n => ∫ t, ‖state a R C (U n t) - V t‖ ∂σ) atTop (𝓝 0) := by
  let W := fun n t => state a R C (U n t)
  let V := fun t => limUnder atTop (fun n => W n t)
  have y : ∀ᵐ t ∂σ, ⇑(V t) =ᵐ[volume] (ball a R).indicator (j t) ∧
      Tendsto (fun n => W n t) atTop (𝓝 (V t)) := by

    filter_upwards [ae_all_iff.mpr h,l] with t b c
    obtain ⟨v,i,e⟩ := limit a R C b c
    have r : V t = v := e.limUnder_eq
    rw [r]
    exact ⟨i,e⟩
  have f n : AEStronglyMeasurable (W n) σ :=
    (state_cont a R C).comp_aestronglyMeasurable (m n)
  have v := y.mono (fun _ e => e.2)
  have d : ∀ᵐ t ∂σ, ‖V t‖ ≤ ‖bound a R C‖ := by
    filter_upwards [v] with t i
    exact le_of_tendsto' i.norm (fun _ => norm_le ..)
  have r : Integrable V σ :=
    (integrable_const ‖bound a R C‖).mono' (aestronglyMeasurable_of_tendsto_ae atTop f v) d
  have k n : Integrable (W n) σ :=
    (integrable_const ‖bound a R C‖).mono' (f n) (ae_of_all _ (fun _ => norm_le ..))
  refine ⟨V,r,y.mono (fun _ e => e.1),fun n => ((k n).sub r).norm,?_⟩
  have z : (∫ _ : X, (0:ℝ) ∂σ) = 0 := by simp
  rw [← z]

  refine tendsto_integral_of_dominated_convergence
    (fun _ => ‖bound a R C‖ + ‖bound a R C‖)
    (fun n => ((k n).sub r).norm.aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n
    filter_upwards [d] with t i
    rw [norm_norm]
    exact (norm_sub_le ..).trans (add_le_add (norm_le ..) i)
  filter_upwards [v] with t e
  simpa only [sub_self,norm_zero] using (e.sub_const (V t)).norm

end Current
end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
