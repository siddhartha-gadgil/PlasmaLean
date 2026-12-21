/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGaussianMoment
public import PlasmaLean.Design.CircularPhaseContact

/-! # Positive mass for thermal launches from open spatial regions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Liouville

open Set MeasureTheory Lorentz

/-- Every nonempty open spatial region admits a positive mass of launches
for both particle and energy weighting. No decay hypothesis is needed for
positivity, since one can restrict to an open set of nonzero velocities. -/
theorem positive_launch {U : Set Vec3} (hu : IsOpen U) (ne : U.Nonempty)
    (β : ℝ) (energy : Bool) : ensemble (weight β energy) (position ⁻¹' U) ≠ 0 := by
  have cs : Continuous speedSq := by unfold speedSq; fun_prop
  have cp : Continuous position := by
    apply continuous_pi
    intro i
    fin_cases i <;> exact continuous_apply _
  have ho := (isOpen_lt (continuous_const (y := (0 : ℝ))) cs).inter (hu.preimage cp)
  obtain ⟨a, ha⟩ := ne
  let x : Phase := ![a 0, a 1, a 2, 1, 0, 0]
  have hx : position x = a := by funext i; fin_cases i <;> rfl
  have hs : 0 < speedSq x := by norm_num [speedSq, x]
  unfold ensemble
  rw [Ne, withDensity_apply_eq_zero ((measurable_weight β energy).comp cs.measurable)]
  apply ne_of_gt
  refine lt_of_lt_of_le (ho.measure_pos volume ⟨x, hs, show position x ∈ U from hx.symm ▸ ha⟩)
    (measure_mono ?_)
  rintro y ⟨hy, hU⟩
  refine ⟨?_, hU⟩
  change 0 < speedSq y at hy
  apply ne_of_gt
  apply ENNReal.ofReal_pos.mpr
  exact mul_pos (by split <;> positivity) (Real.exp_pos _)

end PlasmaLean.Circular.Liouville
