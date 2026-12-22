/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSlitHol
public import PlasmaLean.Design.CircularSlitDeriv

/-! # Exact pressure increments at a straight seed momentum -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Metric

namespace ComplexMetric

variable {f : ComplexMetric} {v : Angles} {p q y t : ℂ}

theorem Good.seed_ne (h : f.Good t v (v.1,p)) : f.root t v p ≠ 0 := by
  rw [root,sqrt_eq_exp (Complex.slitPlane_ne_zero h.slit)]
  exact Complex.exp_ne_zero _

theorem root_difference (f : ComplexMetric) (v : Angles) (t p : ℂ) :
    (f.root t v p - f.root 0 v p) * (f.root t v p + f.root 0 v p) = 2*t*f.c v := by
  rw [mul_comm,← sq_sub_sq,root,root,square,square]
  unfold disc level
  ring

theorem Good.sum_ne (h₀ : f.Good 0 v (v.1,p)) (t : ℂ) :
    f.root t v p + f.root 0 v p ≠ 0 := by
  intro zero
  have a := f.root_difference v t p
  rw [zero,mul_zero] at a
  have c : f.c v ≠ 0 := h₀.nz
  have e : t = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp a.symm).resolve_right c)).resolve_left
    (by norm_num)
  subst t
  rw [← two_mul] at zero
  exact mul_ne_zero (by norm_num) h₀.seed_ne zero

theorem gauge_formulas (h₀ : f.Good 0 v (v.1,p)) (ht : f.Good t v (v.1,p))
    (hq : f.H 0 v (v.1,p) = -q) (hy : f.V 0 v (v.1,p) = y) :
    let r := f.root 0 v p
    let s := f.root t v p
    f.H t v (v.1,p) + q = -2*t/(s+r) ∧
    f.V t v (v.1,p) - y = -2*t*f.det v*p/((s+r)*s*r) ∧
    fderiv ℂ (f.V t v) (v.1,p) (0,1) = f.det v*(f.e v+2*t)/s^3 := by
  have c : f.c v ≠ 0 := h₀.nz
  have r := h₀.seed_ne
  have s := ht.seed_ne
  have n := h₀.sum_ne t
  have e := f.root_difference v t p
  refine ⟨?_,?_,(ht.deriv ht.fixed.1 ht.fixed.2).2⟩
  · rw [show q = -f.H 0 v (v.1,p) by rw [hq,neg_neg]]
    simp only [H]
    field_simp
    linear_combination -e
  · rw [← hy]
    simp only [V]
    field_simp
    linear_combination -f.det v * p * e

end ComplexMetric
end PlasmaLean.Circular.CoilControl.Newton
