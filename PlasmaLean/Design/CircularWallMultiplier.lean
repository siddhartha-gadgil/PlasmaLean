/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallSmooth

/-! # Uniform first-derivative bounds for periodic analytic multipliers -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

theorem multiplier_bound {a : Plane → ℂ} (ca : ContDiff ℝ 1 a)
    (pa : ∀ x y, a (x+2*π,y) = a (x,y)) (pu : ∀ x y, a (x,y+2*π) = a (x,y)) :
    ∃ A : ℝ, 0 < A ∧ ∀ z, ‖a z‖ ≤ A ∧ ‖fderiv ℝ a z‖ ≤ A := by
  let f := fun z => ‖a z‖ + ‖fderiv ℝ a z‖
  have cf : Continuous f := ca.continuous.norm.add (ca.continuous_fderiv one_ne_zero).norm
  have per (v : Plane) (h : ∀ z, a (z+v) = a z) (z) : f (z+v) = f z := by
    unfold f
    rw [h,← fderiv_comp_add_right,funext h]
  obtain ⟨A,pA,bd⟩ := periodic_scalar_bound cf
    (fun x y => by simpa using per (2*π,0) (fun ⟨u,v⟩ => by simp [pa]) (x,y))
    (fun x y => by simpa using per (0,2*π) (fun ⟨u,v⟩ => by simp [pu]) (x,y))
  refine ⟨A,pA,fun z => ?_⟩
  have e := (le_abs_self _).trans (bd z)
  unfold f at e
  exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans e,
    (le_add_of_nonneg_left (norm_nonneg _)).trans e⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
