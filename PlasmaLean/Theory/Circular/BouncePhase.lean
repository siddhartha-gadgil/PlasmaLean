/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Circular.PhaseIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The regularized bounce orbit through both turning points -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular
open Set Real

def phaseAngle (l r u : ℝ) := (l+r)/2-(r-l)/2*Real.cos u

def phaseVelocity (l r : ℝ) (g : ℝ → ℝ) (u : ℝ) :=
  (r-l)/2*Real.sin u*Real.sqrt (2*g (phaseAngle l r u))

def phaseClock (l r : ℝ) (g w : ℝ → ℝ) (u : ℝ) :=
  w (phaseAngle l r u)/Real.sqrt (2*g (phaseAngle l r u))

theorem phase_orbit {l r : ℝ} {g w f : ℝ → ℝ} (lt : l < r)
    (eq : ∀ x, f x = (x-l)*(r-x)*g x) (cg : ∀ x ∈ Icc l r, DifferentiableAt ℝ g x)
    (pg : ∀ x ∈ Icc l r, 0 < g x) (pw : ∀ x ∈ Icc l r, 0 < w x) (u : ℝ) :
    let t := phaseAngle l r u
    let v := phaseVelocity l r g u
    let D := phaseClock l r g w u
    0 < D ∧ v^2/2 = f t ∧ HasDerivAt (phaseAngle l r) (D*(v/w t)) u ∧
      HasDerivAt (phaseVelocity l r g) (D*(deriv f t/w t)) u := by
  let t := phaseAngle l r u
  let h := (r-l)/2
  let y := Real.sqrt (2*g t)
  have mem : t ∈ Icc l r := phase_mem lt u
  have wt := pw t mem
  have gt : 0 < 2*g t := mul_pos (by norm_num) (pg t mem)
  have yt : 0 < y := Real.sqrt_pos.mpr gt
  have ys : y^2 = 2*g t := Real.sq_sqrt gt.le
  have da : HasDerivAt (phaseAngle l r) (h*sin u) u := by
    convert ((Real.hasDerivAt_cos u).const_mul h).const_sub ((l+r)/2) using 1
    · rfl
    · ring
  have e : (t-l)*(r-t) = (h*sin u)^2 := by
    rw [mul_pow,Real.sin_sq]
    unfold t phaseAngle h
    ring
  have dg := (cg t mem).hasDerivAt
  have df : deriv f t = ((1*(r-t)+(t-l)*(-1))*g t + (t-l)*(r-t)*deriv g t) := by
    rw [funext eq]
    exact ((((hasDerivAt_id' t).sub_const l).mul
      ((hasDerivAt_id' t).const_sub r)).mul dg).deriv
  refine ⟨div_pos wt yt,?_,?_,?_⟩
  · change (h*sin u*y)^2/2 = f t
    rw [eq,e,mul_pow (h*sin u),ys]
    ring
  · change HasDerivAt _ (w t/y * (h*sin u*y/w t)) _
    convert da using 1
    field_simp
  · have dy := ((dg.comp u da).const_mul 2).sqrt gt.ne'
    have dv := ((Real.hasDerivAt_sin u).const_mul h).mul dy
    change HasDerivAt _ (w t/y * (deriv f t/w t)) _
    convert dv using 1
    · rfl
    change w t/y * (deriv f t/w t) =
      h*cos u*y + (h*sin u)*(2*(deriv g t*(h*sin u))/(2*y))
    have a : 1*(r-t)+(t-l)*(-1) = 2*h*cos u := by unfold t phaseAngle h; ring
    rw [df,a,e]
    field_simp
    ring_nf
    rw [ys]
    ring

end PlasmaLean.Circular
