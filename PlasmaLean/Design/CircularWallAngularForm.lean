/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCutMoments

/-! # The closed angular form associated to a pair of coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open Filter Topology InnerProductSpace

open scoped ComplexConjugate

open MeasureTheory


def angularField (a b : Space → ℝ) (x : Space) :=
  (a x ^ 2 + b x ^ 2)⁻¹ • (a x • gradient b x - b x • gradient a x)

private theorem angular_local {a b : Space → ℝ} (ca : ContDiff ℝ 2 a) (cb : ContDiff ℝ 2 b)
    {x : Space} (hx : a x ≠ 0) :
    ∃ f : Space → ℝ, ContDiffAt ℝ 2 f x ∧ angularField a b =ᶠ[𝓝 x] gradient f := by
  let f := fun y => arctan (b y * (a y)⁻¹)
  refine ⟨f,(cb.contDiffAt.mul (ca.contDiffAt.inv hx)).arctan,?_⟩
  filter_upwards [ca.continuous.continuousAt.eventually_ne hx] with y hy
  have da := (ca.differentiable (by norm_num) y).hasFDerivAt
  have db := (cb.differentiable (by norm_num) y).hasFDerivAt
  have df := (db.mul ((hasDerivAt_inv hy).comp_hasFDerivAt y da)).arctan
  simp only [Pi.mul_apply,Function.comp_apply] at df
  apply ext_inner_right ℝ
  intro v
  unfold f angularField
  rw [real_inner_smul_left,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
    inner_gradient_left,inner_gradient_left,inner_gradient_left,df.fderiv]
  simp
  have pos : 0 < a y ^ 2 + b y ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hy) (sq_nonneg _)
  field_simp
  ring

theorem angular_closed {D : Set Space} {a b : Space → ℝ} (ca : ContDiff ℝ 2 a)
    (cb : ContDiff ℝ 2 b) (pos : ∀ x ∈ D, 0 < a x ^ 2 + b x ^ 2) :
    ClosedTest D (angularField a b) := by
  let U := {x | 0 < a x ^ 2 + b x ^ 2}
  have op : IsOpen U := isOpen_lt continuous_const ((ca.continuous.pow 2).add (cb.continuous.pow 2))
  have loc (x : Space) (hx : x ∈ U) :
      ∃ f : Space → ℝ, ContDiffAt ℝ 2 f x ∧ angularField a b =ᶠ[𝓝 x] gradient f := by
    by_cases h : a x ≠ 0
    · exact angular_local ca cb h
    have nz : b x ≠ 0 := by
      intro he
      simp [U,not_ne_iff.mp h,he] at hx
    obtain ⟨f,cf,eq⟩ := angular_local cb ca nz
    refine ⟨-f,cf.neg,?_⟩
    filter_upwards [eq] with y e
    apply ext_inner_right ℝ
    intro v
    rw [inner_gradient_left,fderiv_neg,neg_apply,← inner_gradient_left,← e]
    simp only [angularField,real_inner_smul_left,inner_sub_left]
    ring
  refine ⟨U,op,fun x hx => pos x hx,?_,?_⟩
  · intro x hx
    obtain ⟨f,cf,eq⟩ := loc x hx
    have c : ContDiffAt ℝ 1 (gradient f) x :=
      (toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp x
        (cf.fderiv_right (by norm_num))
    exact (c.congr_of_eventuallyEq eq).contDiffWithinAt
  · intro x hx
    obtain ⟨f,cf,eq⟩ := loc x hx
    rw [eq.fderiv_eq,QSLinear.curlOp_fderiv_gradient cf]

end PlasmaLean.Circular.Construction.Flow.Persist
