/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRigidDerivative

/-! # Nonvanishing of the averaged twist -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Real Set

open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control

theorem mean_twist_ne_zero {τ s : ℝ} {E : Plane → Plane} (ht : τ ≠ 0) (hs : s ≠ 0)
    (sm : SmallError 2 |τ| 1 5 E) (X : ℝ → Plane) (cx : Continuous X)
    (hi : ∀ t, (X t).2 ∈ Ioo (1:ℝ) 5) (w : ℝ → ℝ) (cw : Continuous w)
    (hw : ∀ t, 0 < w t) :
    (∫ t in (0:ℝ)..2*π, deriv (fun u => (twistStep τ s E ((X t).1,u)).1)
      (X t).2 / w t) ≠ 0 := by
  let F := fun t => deriv (fun u => (twistStep τ s E ((X t).1,u)).1) (X t).2 / w t
  have c (t) := (sm.global (X t) (Ioo_subset_Icc_self (hi t))).1
  have eq : F = fun t => s^2 * (τ + (fderiv ℝ E (X t) (0,1)).1) / w t := by
    funext t
    let x := (X t).1
    let I := (X t).2
    have line : HasDerivAt (fun u : ℝ => (x,u)) ((0,1) : Plane) I :=
      (hasDerivAt_const I x).prodMk (hasDerivAt_id' I)
    have cc : ContDiffAt ℝ (↑(2:ℕ)) E (x,I) := c t
    have de : HasDerivAt (fun u => (E (x,u)).1) (fderiv ℝ E (X t) (0,1)).1 I :=
      ((cc.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt I line).fst
    have d := ((((hasDerivAt_id' I).const_mul τ).add de).const_mul (s^2)).const_add
      (x + omega*(2*π))
    simp only [Pi.add_apply,mul_one] at d
    exact congrArg (fun v => v / w t) d.deriv
  have cf : Continuous F := by
    rw [eq]
    have cd : Continuous (fun t => fderiv ℝ E (X t) (0,1)) :=
      continuous_iff_continuousAt.mpr fun t =>
        (((c t).continuousAt_fderiv (by norm_num)).comp cx.continuousAt).clm_apply continuousAt_const
    exact (continuous_const.mul (continuous_const.add cd.fst)).div cw (fun t => (hw t).ne')
  let G := fun y => ∫ t in (0:ℝ)..y, F t
  have d (t) : HasDerivAt G (F t) t :=
    intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable 0 t)
      (cf.stronglyMeasurableAtFilter _ _) cf.continuousAt
  have cg : Continuous G := continuous_iff_continuousAt.mpr fun t => (d t).continuousAt
  intro bad
  have same : G 0 = G (2*π) := intervalIntegral.integral_same.trans bad.symm
  obtain ⟨t,_,zero⟩ := exists_deriv_eq_zero two_pi_pos cg.continuousOn same
  rw [(d t).deriv] at zero
  exact div_ne_zero ((twist_derivative ht hs sm).2 _ _ (hi t)) (hw t).ne' zero

end PlasmaLean.Circular.Construction.Flow
