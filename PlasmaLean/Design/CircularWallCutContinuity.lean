/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallMovedShellEndpoints

/-! # Continuity of both cut integrals -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

private theorem cut_continuous {h : ℝ} {f : BoxPoint → ℝ} (cf : ContinuousOn f (cutBox h)) :
    ContinuousOn (fun x => ∫ r in Icc 0 h, ∫ y in Icc (0:ℝ) (2*π), f (r,x,y))
      (Icc 0 (2*π)) := by
  by_cases hh : 0 ≤ h
  · let g : BoxPoint → BoxPoint := fun p =>
      (max 0 (min h p.1), max 0 (min (2*π) p.2.1), max 0 (min (2*π) p.2.2))
    have cg : Continuous g := by unfold g; fun_prop
    have m {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : max 0 (min a x) ∈ Icc 0 a :=
      ⟨le_max_left _ _, max_le ha (min_le_left _ _)⟩
    have cc : Continuous (f ∘ g) := cf.comp_continuous cg (fun _ =>
      ⟨m hh _, m two_pi_pos.le _, m two_pi_pos.le _⟩)
    have c : Continuous (fun x => ∫ r in Icc 0 h, ∫ y in Icc (0:ℝ) (2*π), (f ∘ g) (r,x,y)) := by
      simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hh,
        ← intervalIntegral.integral_of_le two_pi_pos.le]
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      unfold Function.uncurry
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      exact cc.comp (show Continuous (fun p : Plane × ℝ => (p.1.2,p.1.1,p.2)) by fun_prop)
    apply c.continuousOn.congr
    intro x hx
    apply setIntegral_congr_fun measurableSet_Icc
    intro r hr
    apply setIntegral_congr_fun measurableSet_Icc
    intro y hy
    simp [g,min_eq_right hr.2,min_eq_right hx.2,min_eq_right hy.2,max_eq_right hr.1,
      max_eq_right hx.1,max_eq_right hy.1]
  · simp [Icc_eq_empty_of_lt (lt_of_not_ge hh),continuousOn_const]

theorem cut_continuity {h : ℝ} {f : BoxPoint → ℝ} (cf : ContinuousOn f (cutBox h)) :
    ContinuousOn (fun x => ∫ r in Icc 0 h, ∫ y in Icc (0:ℝ) (2*π), f (r,x,y)) (Icc 0 (2*π)) ∧
    ContinuousOn (fun y => ∫ r in Icc 0 h, ∫ x in Icc (0:ℝ) (2*π), f (r,x,y)) (Icc 0 (2*π)) :=
  ⟨cut_continuous cf, cut_continuous (f := fun p => f (p.1,p.2.2,p.2.1))
    (cf.comp (show ContinuousOn (fun p : BoxPoint => (p.1,p.2.2,p.2.1)) (cutBox h) by
      fun_prop) (fun _ m => ⟨m.1,m.2.2,m.2.1⟩))⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
