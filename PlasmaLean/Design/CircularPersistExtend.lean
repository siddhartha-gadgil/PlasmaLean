/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistNear

/-! # Extending a trajectory by continuing its endpoint velocities -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields Real Axis

theorem extend_path {T : ℝ} {y v : ℝ → Plane} (pt : 0 ≤ T)
    (d : ∀ t ∈ Icc (-T) T, HasDerivAt y (v t) t) (cv : ContinuousOn v (Icc (-T) T)) :
    ∃ Y : ℝ → Plane, ContDiff ℝ 1 Y ∧ EqOn Y y (Icc (-T) T) ∧
      ∀ t ∈ Icc (-T) T, HasDerivAt Y (v t) t := by
  have le : -T ≤ T := by linarith
  let V := fun t => v (projIcc (-T) T le t)
  have c : Continuous V := (continuousOn_iff_continuous_domRestrict.mp cv).comp continuous_projIcc
  have e (t) (ht : t ∈ Icc (-T) T) : V t = v t := by simp [V,projIcc_of_mem le ht]
  let Y := fun t => y (-T) + ∫ u in (-T)..t, V u
  have dy (t : ℝ) : HasDerivAt Y (V t) t :=
    (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable (-T) t)
      (c.stronglyMeasurableAtFilter _ _) c.continuousAt).const_add _
  refine ⟨Y,contDiff_one_iff_deriv.mpr ⟨fun t => (dy t).differentiableAt,?_⟩,?_,
    fun t ht => e t ht ▸ dy t⟩
  · rwa [show deriv Y = V from funext fun t => (dy t).deriv]
  · intro t ht
    have sub : uIcc (-T) t ⊆ Icc (-T) T := by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc_right ht.2
    have h (u : ℝ) (hu : u ∈ uIcc (-T) t) : HasDerivAt y (V u) u := by
      rw [e _ (sub hu)]
      exact d _ (sub hu)
    unfold Y
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (c.intervalIntegrable _ _),add_sub_cancel]

end PlasmaLean.Circular.Construction.Flow.Persist
