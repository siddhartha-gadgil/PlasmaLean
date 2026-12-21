/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPolarAnalytic

/-! # Local recovery of a lifted angle and action from an analytic polar image -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Real Rotation Set Control

open Filter Topology

theorem polar_unwrap {A B : ℝ} (ha : 0 < A) (hb : 0 < B) {T : Plane → Plane} {x : Plane}
    (ct : ContinuousAt T x) (pos : 0 < (T x).2)
    (an : AnalyticAt ℝ (fun y => polarPoint A B (T y)) x) : AnalyticAt ℝ T x := by
  let X (y : Plane) := (polarPoint A B (T y)).1 / A
  let Y (y : Plane) := (polarPoint A B (T y)).2 / (-B)
  have cx : ContDiffAt ℝ ⊤ X x :=
    (an.contDiffAt.fst.div contDiffAt_const ha.ne')
  have cy : ContDiffAt ℝ ⊤ Y x :=
    (an.contDiffAt.snd.div contDiffAt_const (neg_ne_zero.mpr hb.ne'))
  have ex (y) : X y = √(T y).2 * cos (T y).1 := by
    change √(T y).2 * (A*cos (T y).1) / A = _
    rw [mul_left_comm, mul_div_cancel_left₀ _ ha.ne']
  have ey (y) : Y y = √(T y).2 * sin (T y).1 := by
    change √(T y).2 * (-B*sin (T y).1) / (-B) = _
    rw [mul_left_comm, mul_div_cancel_left₀ _ (neg_ne_zero.mpr hb.ne')]
  let a := (T x).1
  let N (y) := Y y * cos a - X y * sin a
  let D (y) := X y * cos a + Y y * sin a
  have num (y) : N y = √(T y).2 * sin ((T y).1-a) := by
    unfold N; rw [ex,ey,sin_sub]; ring
  have den (y) : D y = √(T y).2 * cos ((T y).1-a) := by
    unfold D; rw [ex,ey,cos_sub]; ring
  have nz : D x ≠ 0 := by simpa [den,a] using (sqrt_pos.mpr pos).ne'
  have cn : ContDiffAt ℝ ⊤ N x :=
    (cy.mul contDiffAt_const).sub (cx.mul contDiffAt_const)
  have cd : ContDiffAt ℝ ⊤ D x :=
    (cx.mul contDiffAt_const).add (cy.mul contDiffAt_const)
  have angle : ContDiffAt ℝ ⊤ (fun y => arctan (N y / D y) + a) x :=
    (contDiff_arctan.contDiffAt.comp x (cn.div cd nz)).add contDiffAt_const
  have action : ContDiffAt ℝ ⊤ (fun y => Y y ^ 2 + X y ^ 2) x := (cy.pow 2).add (cx.pow 2)
  have near : ∀ᶠ y in 𝓝 x, (T y).1-a ∈ Ioo (-(π/2)) (π/2) :=
    (ct.fst.sub continuousAt_const).eventually
      (isOpen_Ioo.eventually_mem (by simp [Real.pi_pos]))
  apply (angle.analyticAt.prod action.analyticAt).congr
  filter_upwards [near,ct.snd.eventually (lt_mem_nhds pos)] with y hy py
  apply Prod.ext
  · change arctan (N y / D y) + a = (T y).1
    rw [num,den,mul_div_mul_left _ _ (sqrt_pos.mpr py).ne',
      ← tan_eq_sin_div_cos,arctan_tan hy.1 hy.2,sub_add_cancel]
  · change Y y ^ 2 + X y ^ 2 = (T y).2
    rw [ex,ey,mul_pow,mul_pow,← mul_add,sin_sq_add_cos_sq,mul_one,sq_sqrt (le_of_lt py)]

end PlasmaLean.Circular.Construction.Flow
