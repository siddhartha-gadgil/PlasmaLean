/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallSolve

/-! # Mean of a periodic rotation difference -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries


theorem rotation_mean {b Ω : ℝ} {v f : ℂ → ℂ} (pb : 0 < b)
    (hol : ∀ z : ℂ, |z.im| < b → DifferentiableAt ℂ v z)
    (per : ∀ z : ℂ, v (z+2*π) = v z)
    (shift : ∀ z : ℂ, |z.im| < b → v (z+Ω)-v z = f z) : avg f = 0 := by
  let V := fun x : ℝ => v x
  have cv : Continuous V := continuous_iff_continuousAt.mpr fun t =>
    (hol t (by simp [pb])).continuousAt.comp Complex.continuous_ofReal.continuousAt
  have pv : Function.Periodic V (2*π) := by
    intro t
    simp [V,per]
  have e : (fun t : ℝ => f t) = (fun t : ℝ => V (t+Ω) - V t) := by
    funext t
    simpa only [V,Complex.ofReal_add] using (shift t (by simp [pb])).symm
  have c : Continuous (fun t : ℝ => V (t+Ω)) := cv.comp (continuous_id.add continuous_const)
  rw [avg_eq,e,intervalIntegral.integral_sub (c.intervalIntegrable _ _)
    (cv.intervalIntegrable _ _),intervalIntegral.integral_comp_add_right,zero_add,
    add_comm (2*π) Ω,pv.intervalIntegral_add_eq Ω 0,zero_add,sub_self,mul_zero]

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
