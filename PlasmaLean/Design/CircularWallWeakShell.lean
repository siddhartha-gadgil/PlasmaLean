/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallLeastShell
public import PlasmaLean.Design.CircularWallGradientTest
public import PlasmaLean.Design.CircularWallCurlTest

/-! # Weak vacuum equations for the unique minimum at fixed closed-form moments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation


namespace Persist
open Metric

def WeakShell (D : Set Space) (V : Space → Space) :=
  (∀ ψ : Space → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
    (∫ x in D, fderiv ℝ ψ x (V x)) = 0) ∧
  ∀ φ : Space → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ D →
    ∀ i j : Fin 3, (∫ x in D, fderiv ℝ φ x (coordVec i) * V x j -
      fderiv ℝ φ x (coordVec j) * V x i) = 0

theorem LeastShell.weak {D : Set Space} {v : ShellL2 D} {B : Space → Space}
    (a : LeastShell D B v) (cp : IsCompact D)
    (div : ∀ ψ : Space → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∫ x in D, fderiv ℝ ψ x (B x)) = 0) : WeakShell D v := by
  constructor
  · intro ψ reg k
    obtain ⟨cg,z⟩ := gradient_test reg
    have m := a.1 (gradient ψ) ⟨univ,isOpen_univ,subset_univ _,cg.contDiffOn,fun x _ => z x⟩
    simp_rw [real_inner_comm (gradient ψ _) _,inner_gradient_left] at m
    exact m.trans (div ψ (reg.of_le (by norm_num)) k)
  intro φ reg k supp i j
  let Z := fun x => fderiv ℝ φ x (coordVec i) • coordVec j -
    fderiv ℝ φ x (coordVec j) • coordVec i
  have c := reg.continuous_fderiv one_ne_zero
  have cz : Continuous Z := by unfold Z; fun_prop
  have mz := shell_mem cp cz.continuousOn
  have test (F : Space → Space) : (∫ x in D, inner ℝ (mz.toLp Z x) (F x)) =
      ∫ x in D, fderiv ℝ φ x (coordVec i) * F x j - fderiv ℝ φ x (coordVec j) * F x i := by
    apply integral_congr_ae
    filter_upwards [mz.coeFn_toLp] with x hx
    simp [hx,Z,inner_sub_left,real_inner_smul_left,coordVec]
  rw [← test v,← L2.inner_def,real_inner_comm]
  apply a.2.1
  rintro F ⟨U,op,sub,cf,z⟩
  rw [test]
  exact curl_test op sub cf z reg k supp i j

end Persist

end PlasmaLean.Circular.Construction.Flow
