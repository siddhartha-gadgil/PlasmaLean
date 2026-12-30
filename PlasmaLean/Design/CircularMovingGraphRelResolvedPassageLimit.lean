/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageSide

/-! # A lower bound on the mass supporting a sequence of readings -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved
open Rel.Mild Mild.Pulse.Spatial Cuts
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open scoped Classical Interval
open Bath.Burn.Retain

namespace Orbit.Magnetic.Passage

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4} {P : Measure Book}
    {u v : Jet Phase} {z : Book} {g : Phase → ℝ} {h χ : Space → ℝ} {C : ℝ}
open Resolved.Maximal

/-- A bounded reading which eventually vanishes on each history missing
the target can only have a sustained positive mean if the target is reached
on a set of positive mass. No measurability of the target is required. -/
theorem supported_limit [IsFiniteMeasure P] {G : ℕ → Book → ℝ} {E : Set Book} {a : ℝ}
    (v : ∀ n, Integrable (G n) P) (b : ∀ n, ∀ᵐ z ∂P, ‖G n z‖ ≤ C)
    (zero : ∀ᵐ z ∂P, z ∉ E → ∀ᶠ n in atTop, G n z = 0)
    (lo : ∀ᶠ n in atTop, a ≤ ∫ z, G n z ∂P) :
    a ≤ C * P.real E := by
  let S := toMeasurable P E
  have m : MeasurableSet S := measurableSet_toMeasurable _ _
  have h : P.real S = P.real E := by simp [S,measureReal_def]
  have c : Tendsto (fun n => ∫ z in Sᶜ, G n z ∂P) atTop (𝓝 0) := by
    have t : ∀ᵐ z ∂P.restrict Sᶜ, Tendsto (fun n => G n z) atTop (𝓝 (0:ℝ)) := by
      filter_upwards [ae_restrict_mem m.compl,ae_restrict_of_ae zero] with z p q
      exact tendsto_const_nhds.congr' ((q (fun i => p (subset_toMeasurable P E i))).mono
        fun _ r => r.symm)
    simpa using tendsto_integral_of_dominated_convergence (F:=G) (f:=fun _ => 0)
      (μ:=P.restrict Sᶜ) (fun _ => C) (fun n => (v n).aestronglyMeasurable.restrict)
      (integrable_const _) (fun n => ae_restrict_of_ae (b n)) t
  refine le_of_tendsto_of_tendsto tendsto_const_nhds
    (show Tendsto (fun n => C * P.real S + ∫ z in Sᶜ, G n z ∂P) atTop (𝓝 (C * P.real E))
      from by simpa only [add_zero,h] using (tendsto_const_nhds (x:=C * P.real S)).add c) ?_
  filter_upwards [lo] with n j
  rw [← integral_add_compl m (v n)] at j
  exact j.trans (add_le_add_left ((le_abs_self _).trans
    (norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top P S)
      (ae_restrict_of_ae (b n)))) _)

end Orbit.Magnetic.Passage
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
