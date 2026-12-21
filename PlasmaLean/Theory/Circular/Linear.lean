/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Circular.Transport
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Unscaled transverse variational equation for the circular orbit -/
@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Linear
open Rotation Real

/-- Radial displacement, with initial value x because b(0) = 1. -/
def R (x y t : ℝ) := X 3 (5/2) omega x y t / √(2-cos t)

/-- Vertical displacement in physical coordinates. -/
def Z (x y t : ℝ) := Y 3 (5/2) omega x y t / √(2-cos t)

/-- The strength scaling contributes exactly minus half the logarithmic slope. -/
theorem unscale {f : ℝ → ℝ} {t u : ℝ} (h : HasDerivAt f u t) :
    HasDerivAt (fun a => f a / √(2-cos a))
      (u / √(2-cos t) - sin t / (2*(2-cos t)) * (f t / √(2-cos t))) t := by
  have hp : 0 < 2-cos t := by linarith [cos_le_one t]
  have hb : HasDerivAt (fun a => 2-cos a) (sin t) t := by
    simpa using (hasDerivAt_cos t).const_sub (2:ℝ)
  have hs := (Control.strength t).ne'
  convert h.div (hb.sqrt hp.ne') hs using 1
  field_simp
  have e := sq_sqrt hp.le
  linear_combination -(f t * sin t) * e

/-- Flux-normalized dynamics in laboratory coordinates. -/
theorem normalized (x y t : ℝ) :
    let r := X 3 (5/2) omega x y t
    let z := Y 3 (5/2) omega x y t
    HasDerivAt (X 3 (5/2) omega x y) (5/2*(-sin (6*t)*r + cos (6*t)*z)) t ∧
    HasDerivAt (Y 3 (5/2) omega x y) (5/2*(cos (6*t)*r + sin (6*t)*z)) t := by
  obtain ⟨hr,hz⟩ := fundamental irrational_omega.ne_zero omega_sq x y t
  dsimp only
  rw [show (6:ℝ)*t = 2*(3*t) by ring, sin_two_mul,cos_two_mul']
  constructor
  · convert hr using 1; ring
  · convert hz using 1; ring

/-- Exact physical equation using the transverse Hessian entries divided by b. -/
theorem physical (x y t : ℝ) :
    let r := R x y t
    let z := Z x y t
    let b := 2 - cos t
    HasDerivAt (R x y)
      (((-sin t/2 - 5/2*b*sin (6*t))*r + (5/2*b*cos (6*t))*z)/b) t ∧
    HasDerivAt (Z x y)
      (((5/2*b*cos (6*t))*r + (-sin t/2 + 5/2*b*sin (6*t))*z)/b) t := by
  obtain ⟨hr,hz⟩ := normalized x y t
  have hp : 0 < 2-cos t := by linarith [cos_le_one t]
  have hs := (Control.strength t).ne'
  dsimp only [R,Z]
  constructor
  · convert unscale hr using 1
    · rfl
    field_simp
    ring
  · convert unscale hz using 1
    · rfl
    field_simp
    ring

/-- Identity initial data. -/
theorem start (x y : ℝ) : R x y 0 = x ∧ Z x y 0 = y := by
  norm_num [R,Z,(initial 3 (5/2) omega x y).1,(initial 3 (5/2) omega x y).2]

/-- The linearized solutions have no nontrivial periodic member. -/
theorem aperiodic {k : ℕ} (hk : k ≠ 0) {x y : ℝ}
    (hr : R x y (k*(2*π)) = x) (hz : Z x y (k*(2*π)) = y) : x = 0 ∧ y = 0 := by
  apply no_resonance hk
  · simpa [R, cos_nat_mul_two_pi, show (2:ℝ)-1=1 by norm_num] using hr
  · simpa [Z, cos_nat_mul_two_pi, show (2:ℝ)-1=1 by norm_num] using hz

end PlasmaLean.Circular.Linear
