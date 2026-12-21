/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRigidChart

/-! # Strict twist on the action strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open Fields Forms Contract
open scoped RealInnerProductSpace
open PlasmaLean.Circular.CoilControl.Newton

open scoped Topology

theorem twist_derivative {τ s : ℝ} {E : Plane → Plane} (ht : τ ≠ 0) (hs : s ≠ 0)
    (sm : SmallError 2 |τ| 1 5 E) :
    ContinuousOn (twistStep τ s E) (univ ×ˢ Icc (1:ℝ) 5) ∧
    ∀ x I, I ∈ Ioo (1:ℝ) 5 → deriv (fun t => (twistStep τ s E (x,t)).1) I ≠ 0 := by
  constructor
  · intro z hz
    have c := (sm.global z hz.2).1.continuousAt
    apply ContinuousAt.continuousWithinAt
    unfold twistStep
    fun_prop
  intro x I hi
  obtain ⟨c,b⟩ := sm.global (x,I) (Ioo_subset_Icc_self hi)
  have bd := b 1 (by norm_num)
  rw [norm_iteratedFDeriv_one] at bd
  let D := fderiv ℝ E (x,I)
  have small : |(D (0,1)).1| < |τ| := by
    rw [← Real.norm_eq_abs]
    refine ((norm_fst_le _).trans (D.le_opNorm _)).trans_lt ?_
    simpa [Prod.norm_def] using bd
  have nz : τ + (D (0,1)).1 ≠ 0 := by
    intro eq
    have b := (div_lt_one (abs_pos.mpr ht)).mpr small
    rw [show (D (0,1)).1 = -τ by linarith,abs_neg,div_self (abs_ne_zero.mpr ht)] at b
    exact (lt_irrefl _ b)
  have line : HasDerivAt (fun t : ℝ => (x,t)) ((0,1) : Plane) I :=
    (hasDerivAt_const I x).prodMk (hasDerivAt_id' I)
  have de : HasDerivAt (fun t => (E (x,t)).1) (D (0,1)).1 I :=
    ((c.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt I line).fst
  have d := ((((hasDerivAt_id' I).const_mul τ).add de).const_mul (s^2)).const_add
    (x + omega*(2*π))
  change deriv (fun t => x + omega*(2*π) + s^2 * (τ*t + (E (x,t)).1)) I ≠ 0
  simp only [Pi.add_apply,mul_one] at d
  rw [d.deriv]
  exact mul_ne_zero (pow_ne_zero _ hs) nz

end PlasmaLean.Circular.Construction.Flow
