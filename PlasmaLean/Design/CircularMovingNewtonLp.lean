/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingNewtonScale
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! # Square integrability of the regularized Newtonian field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newtonian
open Fields Set Filter Topology MeasureTheory
open scoped ContDiff InnerProductSpace
open Fields.QSRank Forms Vacuum


variable (D : Set Space) (y : Space) {r : ℝ} (pr : 0 < r)

private theorem far_decay (v : Space) (hv : 1 ≤ ‖v‖) :
    ‖inverseCube v‖ ^ 2 ≤ 4 * (1 + ‖v‖^2) ^ (-(4:ℝ)/2) := by
  have pv : 0 < ‖v‖ := by linarith
  rw [inverseCube,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (‖v‖^3)⁻¹),
    show -(4:ℝ)/2 = -((2:ℕ) : ℝ) by norm_num,
    Real.rpow_neg (by positivity),Real.rpow_natCast]
  field_simp
  have h : 1 + ‖v‖^2 ≤ 2 * ‖v‖^2 := by nlinarith
  nlinarith [pow_le_pow_left₀ (by positivity) h 2]

theorem pole_memLp : MemLp (pole D y pr).Y 2 volume := by
  have cy := (pole D y pr).cy.continuous
  apply (memLp_two_iff_integrable_sq_norm cy.aestronglyMeasurable).mpr
  let S := Metric.closedBall y (max r 1)
  have cp : IsCompact S := isCompact_closedBall _ _
  have cn := cy.norm.pow 2
  rw [← integrableOn_univ, ← union_compl_self S,integrableOn_union]
  refine ⟨cn.continuousOn.integrableOn_compact cp,?_⟩
  have dim : (Module.finrank ℝ Space : ℝ) < 4 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hi := ((integrable_rpow_neg_one_add_norm_sq (μ := volume) dim).comp_sub_right y).const_mul 4
  apply Integrable.mono' hi.integrableOn cn.aestronglyMeasurable
  filter_upwards [ae_restrict_mem cp.measurableSet.compl] with x hx
  have he : max r 1 ≤ ‖x-y‖ := by
    rw [← dist_eq_norm]
    exact le_of_not_ge (fun h => hx (Metric.mem_closedBall.mpr h))
  change ‖‖(pole D y pr).Y x‖^2‖ ≤ _
  rw [(pole_outside D y pr ((le_max_left _ _).trans he)).2,norm_neg,
    Real.norm_of_nonneg (sq_nonneg _)]
  exact far_decay (x-y) ((le_max_right _ _).trans he)

end PlasmaLean.Circular.CoilControl.Newtonian
