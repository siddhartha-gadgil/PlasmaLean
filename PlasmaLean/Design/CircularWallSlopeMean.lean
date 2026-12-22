/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSixScaled

/-! # Mean tangent of a degree-one lifted curve -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

theorem slope_mean {b : ℝ} {X : ℂ → Angles} (pb : 0 < b)
    (hol : ∀ z : ℂ, |z.im| < b → DifferentiableAt ℂ X z)
    (per : ∀ z, X (z+2*π) = X z + ((2*π,0) : Angles)) (Ω : ℝ) :
    avg (fun z => (deriv X (z+Ω)).1) = 1 ∧ avg (fun z => (deriv X (z+Ω)).2) = 0 := by
  have op : IsOpen {z : ℂ | |z.im| < b} := isOpen_lt Complex.continuous_im.abs continuous_const
  have dx : DifferentiableOn ℂ X {z : ℂ | |z.im| < b} :=
    fun z hz => (hol z hz).differentiableWithinAt
  have a (t : ℝ) : AnalyticAt ℂ X ((t:ℂ)+Ω) :=
    dx.analyticAt (op.mem_nhds (by simp [pb]))
  have c : Continuous (fun t : ℝ => deriv X ((t:ℂ)+Ω)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (a t).deriv.continuousAt.comp (f := fun s : ℝ => (s:ℂ)+Ω) (by fun_prop)
  have d (t : ℝ) : HasDerivAt (fun s : ℝ => X ((s:ℂ)+Ω)) (deriv X ((t:ℂ)+Ω)) t := by
    have ds : HasDerivAt (fun s : ℝ => (s:ℂ)+Ω) 1 t :=
      (Complex.ofRealCLM.hasDerivAt).add_const _
    have v := (a t).differentiableAt.hasDerivAt.scomp t ds
    rw [one_smul] at v
    exact v
  have h : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  rw [avg_eq,avg_eq,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => (X ((t:ℂ)+Ω)).1) (fun t _ => (d t).fst) (c.fst.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => (X ((t:ℂ)+Ω)).2) (fun t _ => (d t).snd) (c.snd.intervalIntegrable _ _)]
  push_cast
  rw [add_comm (2*(π:ℂ)),per]
  simp
  field_simp

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
