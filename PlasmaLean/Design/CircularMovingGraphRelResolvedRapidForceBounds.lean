/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRapidForceLayer

/-! # Bounds for a local C² coordinate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Classical Interval
namespace Orbit
open Gross.Tree.Kinetic
open Bath.Burn.Retain

open Gross Gross.Tree Transition
open Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic
namespace Magnetic.Rapid

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {k : Collar B} {ℓ r P V t L : ℝ} {s : Phase}

theorem field_bounds (m : Mask k) (c : C2 k) (a : IsCompact (closure k.Ω)) :
    ∃ C, Bounds m C := by
  have z := a.of_isClosed_subset (strip_closed k (k.δ/2))
    (show k.strip (k.δ/2) ⊆ closure k.Ω from fun _ q => q.1)
  obtain ⟨C₁,u⟩ := a.exists_bound_of_continuousOn (normal_one m c).continuous.continuousOn
  obtain ⟨C₂,v⟩ := a.exists_bound_of_continuousOn
    ((normal_one m c).continuous_fderiv (by simp)).continuousOn
  obtain ⟨C₃,w⟩ := z.exists_bound_of_continuousOn
    (k.field.mono (k.strip_subset (half_lt_self k.positive)))
  refine ⟨max (1:ℝ) (max C₁ (max C₂ C₃)), lt_max_of_lt_left one_pos,
    fun x p => (u x (subset_closure p)).trans ?_,
    fun x p => (v x (subset_closure p)).trans ?_,fun x p => (w x p).trans ?_⟩
  all_goals simp

variable {m : Mask k} {C : ℝ} {x : Space}

theorem Bounds.move (b : Bounds m C) (c : C2 k)
    (q : 0 < ℓ) (u : ℓ⁻¹ • x ∈ k.Ω) (i : Fin 4) (p : Space) :
    ‖fderiv ℝ (vector m ℓ) x (SI.speed i p)‖ ≤ C * SI.light / ℓ^2 := by
  rw [vector_rule m c,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (b.slope _ u) (norm_nonneg _))) (by positivity)).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  have := b.positive
  calc
    _ ≤ ℓ⁻¹ * (C * (ℓ⁻¹ * SI.light)) := by gcongr; exact speed_cap i p
    _ = _ := by ring

end Magnetic.Rapid
end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
