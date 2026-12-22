/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallClearance

/-! # Local inversion of regular vacuum charts -/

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

theorem chart_inverse {P : BoxPoint → Space} {p : BoxPoint} (cp : ContDiffAt ℝ 1 P p)
    (nz : boxJac cartEquiv P p ≠ 0) :
    ∃ D : Space → BoxPoint, ContDiffAt ℝ 1 D (P p) ∧ ∀ᶠ x in 𝓝 p, D (P x) = x := by
  let A := cartEquiv.symm.toContinuousLinearMap.comp (fderiv ℝ P p)
  have unit : IsUnit A := by
    apply ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.mpr
    apply (LinearMap.isUnit_iff_isUnit_det _).mpr
    exact isUnit_iff_ne_zero.mpr (abs_ne_zero.mp nz)
  let L := (ContinuousLinearEquiv.ofUnit unit.unit).trans cartEquiv
  have h : (L : BoxPoint →L[ℝ] Space) = fderiv ℝ P p := by
    apply ContinuousLinearMap.ext
    intro x
    change cartEquiv (cartEquiv.symm (fderiv ℝ P p x)) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have d : HasStrictFDerivAt P (L : BoxPoint →L[ℝ] Space) p := by
    rw [h]
    exact cp.hasStrictFDerivAt (cp.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  let e := d.toOpenPartialHomeomorph P
  have mem : p ∈ e.source := d.mem_toOpenPartialHomeomorph_source
  refine ⟨e.symm,?_,d.eventually_left_inverse⟩
  change ContDiffAt ℝ 1 e.symm (e p)
  apply e.contDiffAt_symm (f₀' := L) (e.map_source mem)
  · rw [e.left_inv mem]
    exact d.hasFDerivAt
  · rw [e.left_inv mem]
    exact cp

end Persist

end PlasmaLean.Circular.Construction.Flow
