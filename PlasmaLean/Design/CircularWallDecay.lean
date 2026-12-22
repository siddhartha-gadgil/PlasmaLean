/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallEnergy

/-! # Exponential mode energy along a straight cylinder -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open Metric Filter Topology

theorem wall_decay_eq (h w : ℝ) :
    (∫ r in (0:ℝ)..h, 2*w^2 * Real.exp (-2*w*r)) = w - w * Real.exp (-2*w*h) := by
  have der (r : ℝ) : HasDerivAt (fun t : ℝ => -w * Real.exp (-2*w*t))
      (2*w^2 * Real.exp (-2*w*r)) r := by
    convert (((hasDerivAt_id' r).const_mul (-2*w)).exp.const_mul (-w)) using 1
    ring
  have c : Continuous (fun t : ℝ => 2*w^2 * Real.exp (-2*w*t)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => der t)
    (c.intervalIntegrable 0 h)]
  simp
  ring

theorem wall_decay (h w : ℝ) (_ph : 0 ≤ h) (pw : 0 < w) :
    (∫ r in (0:ℝ)..h, 2*w^2 * Real.exp (-2*w*r)) ≤ w := by
  rw [wall_decay_eq]
  exact sub_le_self _ (mul_pos pw (Real.exp_pos _)).le

theorem wall_leak (h w : ℝ) (ph : 0 < h) (pw : 0 < w) :
    w^2 * Real.exp (-2*w*h) ≤ (1/h) * w := by
  rw [show -2*w*h = -(2*w*h) by ring,Real.exp_neg]
  have b : w*h ≤ Real.exp (2*w*h) := by
    linarith [Real.add_one_le_exp (2*w*h),mul_pos pw ph]
  field_simp
  simpa [mul_comm] using b

end Persist

end PlasmaLean.Circular.Construction.Flow
