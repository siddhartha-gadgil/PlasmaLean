/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallSampleShellEndpoints

/-! # Operator norm from the directional derivatives of a cylinder test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


theorem cylinder_derivative {F : ℝ → Plane → ℂ}
    (cf : ContDiff ℝ 1 (Function.uncurry F)) (p : BoxPoint) :
    ‖fderiv ℝ (Function.uncurry F) p‖^2 ≤
      3 * (‖faceDx (F p.1) (1,0) p.2‖^2 + ‖faceDx (F p.1) (0,1) p.2‖^2 +
        ‖normalDx F p.1 p.2‖^2) := by
  let L := fderiv ℝ (Function.uncurry F) p
  have d := (cf.differentiable one_ne_zero p).hasFDerivAt
  have da (w) : faceDx (F p.1) w p.2 = L (0,w) := by
    have e := d.comp p.2
      ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2))
    exact congrArg (fun l : Plane →L[ℝ] ℂ => l w) e.fderiv
  have dn : normalDx F p.1 p.2 = L (1,0) :=
    by
      have e := d.comp_hasDerivAt p.1 ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
      exact e.deriv
  rw [da,da,dn]
  let a : BoxPoint := (0,1,0)
  let b : BoxPoint := (0,0,1)
  let c : BoxPoint := (1,0)
  have bound : ‖L‖ ≤ ‖L a‖ + ‖L b‖ + ‖L c‖ := by
    apply L.opNorm_le_bound (by positivity)
    intro v
    have e : v = v.2.1 • a + v.2.2 • b + v.1 • c := by
      ext <;> simp [a,b,c]
    conv => lhs; rw [e,map_add,map_add,map_smul,map_smul,map_smul]
    apply (norm_add_le _ _).trans
    apply (add_le_add_left (norm_add_le _ _) _).trans
    rw [norm_smul,norm_smul,norm_smul,add_mul,add_mul]
    simp only [mul_comm _ ‖v‖]
    exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right ((norm_fst_le v.2).trans (norm_snd_le v)) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right ((norm_snd_le v.2).trans (norm_snd_le v)) (norm_nonneg _)))
      (mul_le_mul_of_nonneg_right (norm_fst_le v) (norm_nonneg _))
  apply (pow_le_pow_left₀ (norm_nonneg _) bound 2).trans
  change _ ≤ 3 * (‖L a‖^2 + ‖L b‖^2 + ‖L c‖^2)
  nlinarith [sq_nonneg (‖L a‖ - ‖L b‖),sq_nonneg (‖L b‖ - ‖L c‖),sq_nonneg (‖L c‖ - ‖L a‖)]

end PlasmaLean.Circular.Construction.Flow.Persist
