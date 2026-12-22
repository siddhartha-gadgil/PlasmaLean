/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallMovedShellEndpoints

/-! # Rigidity from zero-mean cut tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

private theorem cut_vanish {F : ℝ → ℝ} (cf : ContinuousOn F (Icc 0 (2*π)))
    (pos : ∀ x, 0 ≤ F x) (eq : (∫ x in Icc 0 (2*π), F x) = 0) :
    ∀ x ∈ Icc 0 (2*π), F x = 0 := by
  have ae := (integral_eq_zero_iff_of_nonneg pos (cf.integrableOn_compact isCompact_Icc)).mp eq
  have e := Measure.eqOn_of_ae_eq ae cf continuousOn_const (by
    rw [interior_Icc,closure_Ioo two_pi_pos.ne])
  exact fun _ hx => e hx

theorem cut_variance {F : ℝ → ℝ} (cf : ContinuousOn F (Icc 0 (2*π)))
    (test : ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 (2*π)) → g 0 = 0 → g (2*π) = 0 →
      (∫ x in Icc 0 (2*π), g x) = 0 → (∫ x in Icc 0 (2*π), g x * F x) = 0) :
    ∀ x ∈ Icc 0 (2*π), F x = F 0 := by
  let S := Icc (0:ℝ) (2*π)
  let w := fun x : ℝ => (x*(2*π-x))^2
  have cw : ContinuousOn w S := by unfold w; fun_prop
  have pw (x : ℝ) (hx : x ∈ Ioo 0 (2*π)) : 0 < w x :=
    pow_pos (mul_pos hx.1 (sub_pos.mpr hx.2)) _
  have nz : (∫ x in S, w x) ≠ 0 := by
    intro e
    have m : π ∈ Ioo 0 (2*π) := ⟨pi_pos,by linarith [pi_pos]⟩
    exact (pw _ m).ne' (cut_vanish cw (fun _ => sq_nonneg _) e π (Ioo_subset_Icc_self m))
  let c := (∫ x in S, w x * F x) / (∫ x in S, w x)
  let g := fun x => w x * (F x - c)
  have cg : ContinuousOn g S := cw.mul (cf.sub continuousOn_const)
  have zero : (∫ x in S, g x) = 0 := by
    simp only [g,mul_sub]
    erw [integral_sub ((cw.mul cf).integrableOn_compact isCompact_Icc)
      ((cw.integrableOn_compact isCompact_Icc).mul_const c),integral_mul_const]
    exact sub_eq_zero.mpr (mul_div_cancel₀ _ nz).symm
  have e := test g cg (by simp [g,w]) (by simp [g,w]) zero
  have vanish : (∫ x in S, g x * (F x-c)) = 0 := by
    simp only [mul_sub]
    erw [integral_sub ((cg.mul cf).integrableOn_compact isCompact_Icc)
      ((cg.integrableOn_compact isCompact_Icc).mul_const c),integral_mul_const,zero,zero_mul,
      sub_zero]
    exact e
  have ev := cut_vanish (cg.mul (cf.sub continuousOn_const))
    (fun x => by change 0 ≤ w x * (F x-c) * (F x-c); rw [mul_assoc,← sq]
                 exact mul_nonneg (sq_nonneg _) (sq_nonneg _)) vanish
  have onI : EqOn F (fun _ => c) (Ioo 0 (2*π)) := by
    intro x hx
    by_contra ne
    have e' : F x - c ≠ 0 := sub_ne_zero.mpr ne
    exact mul_ne_zero (mul_ne_zero (pw x hx).ne' e') e' (ev x (Ioo_subset_Icc_self hx))
  have ae : F =ᵐ[volume.restrict S] fun _ => c := by
    rw [Measure.restrict_congr_set (Ioo_ae_eq_Icc.symm)]
    exact onI.aeEq (by simp)
  have eq := Measure.eqOn_of_ae_eq ae cf continuousOn_const (by
    rw [interior_Icc,closure_Ioo two_pi_pos.ne])
  exact fun _ hx => (eq hx).trans (eq (left_mem_Icc.mpr two_pi_pos.le)).symm

end Persist

end PlasmaLean.Circular.Construction.Flow
