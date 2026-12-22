/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingNewton
public import PlasmaLean.Design.CircularMovingPotential

/-! # Scaled and translated regularized Newtonian pole -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newtonian
open Fields Set Filter Topology MeasureTheory
open scoped ContDiff InnerProductSpace
open Fields.QSRank Forms Vacuum


variable (D : Set Space) (y : Space) {r : ℝ} (pr : 0 < r)

private theorem scaled_outside {v : Space} (h : r ≤ ‖v‖) (pr : 0 < r) :
    r⁻¹ * F (r⁻¹ • v) = 1 / ‖v‖ ∧ (-(r⁻¹ ^ 2)) • P (r⁻¹ • v) = -inverseCube v := by
  have e : ‖r⁻¹ • v‖ = r⁻¹ * ‖v‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ r⁻¹)]
  have l : 1 ≤ ‖r⁻¹ • v‖ := by
    rw [e,le_inv_mul_iff₀ pr,mul_one]
    exact h
  rw [outside l,outside_P l,inverseCube,inverseCube,e,smul_smul,smul_smul,← neg_smul]
  have pv : 0 < ‖v‖ := pr.trans_le h
  constructor
  · field_simp
  · congr 1
    field_simp

def pole : SmoothBoundary.Potential D where
  u x := r⁻¹ * F (r⁻¹ • (x-y))
  Y x := (-(r⁻¹ ^ 2)) • P (r⁻¹ • (x-y))
  cu := contDiff_const.mul ((regular.of_le (by norm_num : (1:ℕ∞ω) ≤ 2)).comp
    ((contDiff_const (c := r⁻¹)).smul (contDiff_id.sub (contDiff_const (c := y)))))
  cy := (contDiff_const (c := -(r⁻¹ ^ 2))).smul (regular_P.comp ((contDiff_const (c := r⁻¹)).smul (contDiff_id.sub (contDiff_const (c := y)))))
  decay := by
    have t := tendsto_dist_right_cocompact_atTop y
    apply (tendsto_inv_atTop_zero.comp t).congr'
    filter_upwards [t.eventually (eventually_ge_atTop r)] with x hx
    simpa [dist_eq_norm] using (scaled_outside (v := x-y) (by rwa [← dist_eq_norm]) pr).1.symm
  grad x _ v := by
    have a := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y).const_smul r⁻¹
    have h := hasGradientAt_iff_hasFDerivAt.mp
      ((regular.differentiable (by norm_num) (r⁻¹ • (x-y))).hasGradientAt)
    rw [Newtonian.grad] at h
    have e := (h.comp x a).const_smul r⁻¹
    erw [e.fderiv]
    simp [real_inner_smul_left]
    ring

theorem pole_pos (x : Space) : 0 < (pole D y pr).u x := by
  change 0 < r⁻¹ * F _
  apply mul_pos (by positivity)
  unfold F potential
  split
  · apply div_pos _ (by norm_num)
    nlinarith [sq_nonneg (‖r⁻¹ • (x-y)‖^2)]
  · exact Real.rpow_pos_of_pos (by linarith) _

theorem pole_outside {x : Space} (hx : r ≤ ‖x-y‖) :
    (pole D y pr).u x = 1 / ‖x-y‖ ∧ (pole D y pr).Y x = -inverseCube (x-y) :=
  scaled_outside hx pr

theorem pole_div (x : Space) :
    fieldDiv (pole D y pr).Y x = -(r⁻¹ ^ 3 * g (r⁻¹ • (x-y))) := by
  have a := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y).const_smul r⁻¹
  have d := (((regular_P.differentiable one_ne_zero (r⁻¹ • (x-y))).hasFDerivAt.comp x a).const_smul
    (-(r⁻¹ ^ 2))).fderiv
  rw [← Newtonian.div,fieldDiv,fieldDiv]
  erw [d]
  simp [divOp,Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end PlasmaLean.Circular.CoilControl.Newtonian
