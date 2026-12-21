/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSlitRoot


/-! # Momentum derivatives on the complex slit domain -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Real

open Metric Filter

namespace ComplexMetric

theorem Good.deriv {f : ComplexMetric} {t : ℂ} {z w : Angles} (h : f.Good t z w)
    (dh : DifferentiableAt ℂ (f.H t z) w) (dv : DifferentiableAt ℂ (f.V t z) w) :
    fderiv ℂ (f.H t z) w (0,1) = f.V t z w ∧
    fderiv ℂ (f.V t z) w (0,1) = f.Q t z w := by
  let x := (w.1,z.2)
  let p := w.2
  have hc : f.c x ≠ 0 := h.nz
  have dd : HasDerivAt (f.disc t x) (-(f.det x*(2*p))) p := by
    simpa using! (((hasDerivAt_id' p).fun_pow 2).const_mul (f.det x)).const_sub
      (f.c x * f.level t x)
  have sq : f.root t x p ^ 2 = f.c x * f.level t x - f.det x * p^2 := square _
  have pr : f.root t x p ≠ 0 := by
    intro hz
    exact Complex.slitPlane_ne_zero h.slit (by rw [← show f.root t x p ^ 2 = f.disc t x p from sq,hz]; simp)
  have dr : HasDerivAt (f.root t x) (-(f.det x*p / f.root t x p)) p := by
    have ds : HasDerivAt Complex.sqrt (1/(2*f.root t x p)) (f.disc t x p) := sqrt_deriv h.slit
    convert ds.comp p dd using 1
    · rfl
    ring
  have line : HasDerivAt (fun a : ℂ => (w.1,a)) (0,1) p :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have hd := dh.hasFDerivAt.comp_hasDerivAt p line
  have vd := dv.hasFDerivAt.comp_hasDerivAt p line
  simp only [Function.comp_def,H,V] at hd vd
  constructor
  · have e := hd.unique
      ((((hasDerivAt_id' p).const_mul (f.b x)).fun_sub dr).div_const (f.c x))
    rw [e]
    simp [V,x,p]
  · have e := vd.unique
      (((((hasDerivAt_id' p).const_mul (f.det x)).fun_div dr pr).const_add
        (f.b x)).div_const (f.c x))
    rw [e]
    change _ = f.det x * f.level t x / f.root t x p ^ 3
    field_simp
    linear_combination f.det x * sq

end ComplexMetric

end PlasmaLean.Circular.CoilControl.Newton
