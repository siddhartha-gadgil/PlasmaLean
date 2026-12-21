/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSmoothClose

/-! # Analytic approximation of a periodic scalar function in position and derivative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

theorem scalar_fit (f : ℝ → ℝ) (cf : ContDiff ℝ 17 f) (per : Function.Periodic f (2*π))
    (δ : ℝ) (pd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∃ X, ScalarFit f C δ n X := by
  obtain ⟨c,a,_,sum,eq⟩ := weighted_expansion 15 (f := f) (by simpa using cf) per
  have h : Moment 15 a := sum
  have l : Moment 12 a := h.down (by norm_num)
  have r : Moment 12 (raised a) := (h.down (show 12+1 ≤ 15 by norm_num)).raised_moment
  let C := ∑' i, weight 12 a i
  refine ⟨max 1 C,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  filter_upwards [partial_close l pd,partial_close r pd] with n close slope
  let X := fun z => (c : ℂ) + partialWave a n z
  have dx (z : ℂ) : HasDerivAt X (partialWave (raised a) n z) z :=
    (partial_deriv a n z).const_add _
  refine ⟨X,fun z => (dx z).differentiableAt,?_,?_,?_,?_,?_⟩
  · intro t
    simp [X,partial_real]
  · intro z
    unfold X partialWave
    exact congrArg ((c:ℂ)+·) (Finset.sum_congr rfl fun i _ =>
      harmonicTerm_per (a (i+1)) (i+1) z)
  · intro z hz
    unfold X
    rw [eq,Complex.ofReal_add,add_sub_add_left_eq_sub]
    exact close z hz
  · intro z hz
    have df : HasDerivAt f (CircleEquation.series (raised a) z.re) z.re := by
      rw [funext eq]
      exact (series_deriv (h.down (by norm_num)) _).const_add _
    rw [(dx z).deriv,df.deriv]
    exact slope z hz
  · intro t
    unfold X
    rw [eq,Complex.ofReal_add,add_sub_add_left_eq_sub]
    exact (partial_error l n t).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
