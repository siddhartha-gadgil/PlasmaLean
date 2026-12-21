/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMetricSelection

/-! # Principal square root on the slit plane -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

namespace ComplexMetric

theorem square (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  rw [Complex.sqrt,← Complex.cpow_mul_nat]
  norm_num

theorem sqrt_deriv {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt Complex.sqrt (1/(2*Complex.sqrt z)) z := by
  have h := ((Complex.hasDerivAt_log hz).div_const 2).cexp
  have zn := Complex.slitPlane_ne_zero hz
  have sn : Complex.sqrt z ≠ 0 := by rw [sqrt_eq_exp zn]; exact Complex.exp_ne_zero _
  apply HasDerivAt.congr_of_eventuallyEq (f := fun w => Complex.exp (Complex.log w / 2))
  · convert h using 1
    rw [← sqrt_eq_exp zn]
    field_simp
    exact (square z).symm
  · filter_upwards [eventually_ne_nhds zn] with w hw
    exact sqrt_eq_exp hw

variable (f : ComplexMetric)

def Q (t : ℂ) (z w : Angles) :=
  f.det (w.1,z.2) * f.level t (w.1,z.2) / f.root t (w.1,z.2) w.2 ^ 3

structure Good (t : ℂ) (z w : Angles) : Prop where
  a : DifferentiableAt ℂ f.a (w.1,z.2)
  b : DifferentiableAt ℂ f.b (w.1,z.2)
  c : DifferentiableAt ℂ f.c (w.1,z.2)
  e : DifferentiableAt ℂ f.e (w.1,z.2)
  nz : f.c (w.1,z.2) ≠ 0
  slit : f.disc t (w.1,z.2) w.2 ∈ Complex.slitPlane

def curvature : Setup.Field := fun t z v => f.Q t z (Setup.position v) / v.2.2.1^2

structure Periodic : Prop where
  per : ∀ F ∈ ({f.a,f.b,f.c,f.e} : Set Angular), ∀ x y : ℂ,
    F (x+2*π,y) = F (x,y) ∧ F (x,y+2*π) = F (x,y)

end ComplexMetric

end PlasmaLean.Circular.CoilControl.Newton
