/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapDefs

/-! # Comparison of equal-length traces along a straightened magnetic field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

structure TraceComparison (X Y : Space → Space) (S : AnglePoint → Space) (ω b c : ℝ) where
  F : AnglePoint → ℝ
  cf : ContDiff ℝ 1 F
  pa : ∀ x y, F (x+2*π,y) = F (x,y) + 2*π*b
  pu : ∀ x y, F (x,y+2*π) = F (x,y) + 2*π*c
  pull : ∀ p d, fderiv ℝ F p d = inner ℝ (Y (S p) - X (S p)) (fderiv ℝ S p d)
  forward : ∀ p, ∃ a : ℝ, 0 < a ∧ fderiv ℝ S p (ω,1) = a • X (S p)

namespace TraceComparison
variable {X Y : Space → Space} {S : AnglePoint → Space} {ω b c : ℝ}
    (d : TraceComparison X Y S ω b c)

theorem loss (len : ∀ p, ‖X (S p)‖^2 = ‖Y (S p)‖^2) (p : AnglePoint) :
    ∃ a : ℝ, 0 < a ∧
      2 * fderiv ℝ d.F p (ω,1) = -(a * ‖Y (S p) - X (S p)‖^2) := by
  obtain ⟨a,ha,e⟩ := d.forward p
  refine ⟨a,ha,?_⟩
  rw [d.pull,e,real_inner_smul_right,inner_sub_left,real_inner_self_eq_norm_sq,
    norm_sub_sq_real,len]
  ring

theorem nonpositive (len : ∀ p, ‖X (S p)‖^2 = ‖Y (S p)‖^2) (p : AnglePoint) :
    fderiv ℝ d.F p (ω,1) ≤ 0 := by
  obtain ⟨a,ha,e⟩ := d.loss len p
  linarith [mul_nonneg ha.le (sq_nonneg ‖Y (S p) - X (S p)‖)]

include d in
theorem zero_period (same : ∀ p, Y (S p) = X (S p)) : b = 0 ∧ c = 0 := by
  have eq : ∀ p, d.F p = d.F 0 := by
    intro p
    apply is_const_of_fderiv_eq_zero (d.cf.differentiable one_ne_zero)
    intro q
    exact ContinuousLinearMap.ext fun v => by rw [d.pull,same,sub_self,inner_zero_left]; rfl
  have a := d.pa 0 0
  have u := d.pu 0 0
  rw [eq _,eq ((0,0) : AnglePoint)] at a u
  exact ⟨(mul_eq_zero.mp (by linarith : 2*π*b = 0)).resolve_left two_pi_pos.ne',
    (mul_eq_zero.mp (by linarith : 2*π*c = 0)).resolve_left two_pi_pos.ne'⟩

end TraceComparison

end PlasmaLean.Circular.CoilControl
