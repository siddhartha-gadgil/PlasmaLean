/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCompensatedLog

/-! # Compensated momentum tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Compensated
open Fields MeasureTheory Set Filter Topology Real Metric Bath
open scoped RealInnerProductSpace

variable {ε C P : ℝ} {H : ℝ → ℝ} {p E : Space}

def cost (C : ℝ) := C*C*(C*C)+C*(C*C+C*C)+4

theorem gradient_bound (p0 : 0 < ‖p‖) (l : ‖p‖ ≤ C) (d : DifferentiableAt ℝ (k ε H) ‖p‖)
    (u : |k ε H ‖p‖| ≤ C) (v : |deriv (k ε H) ‖p‖| ≤ C)
    (e : ‖E‖ ≤ C) (c : 1 ≤ C) (sm : |g ε H E p| ≤ 1/4) :
    ‖fderiv ℝ (test ε H E) p‖ ≤ cost C * envelope ε ‖p‖ := by
  have cp := zero_lt_one.trans_le c
  have m := wp ε ‖p‖
  have dp : DifferentiableAt ℝ (test ε H E) p := by
    have n : DifferentiableAt ℝ (fun y : Space => ‖y‖) p :=
      differentiableAt_id.norm ℝ (norm_pos_iff.mp p0)
    have a : DifferentiableAt ℝ (fun y : Space => w ε ‖y‖) p :=
      ((differentiableAt_const _).add (n.pow 2)).inv (show ε^2+‖p‖^2 ≠ 0 by positivity)
    exact a.mul ((differentiableAt_const _).add ((d.comp p n).mul
      (differentiableAt_id.inner ℝ (differentiableAt_const _))))
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by unfold cost envelope; positivity)
  intro V hv
  let z (t : ℝ) := p+t • V
  have zp : z 0 = p := by simp [z]
  have dz : HasDerivAt z V 0 := by
    simpa [z] using (((hasDerivAt_id' (0:ℝ)).smul_const V).const_add p)
  have d' : HasFDerivAt (test ε H E) (fderiv ℝ (test ε H E) p) (z 0) :=
    zp.symm ▸ dp.hasFDerivAt
  have eq := (d'.comp_hasDerivAt 0 dz).unique (drift_eq dz (hasDerivAt_const _ E)
    (by rwa [zp]) (by rwa [zp]))
  rw [zp] at eq
  rw [eq,Real.norm_eq_abs,drift,abs_mul,abs_of_nonneg m]
  have h := dg_bound p0 l u v e (show ‖(0:Space)‖ ≤ C by simpa using cp.le)
    (show ‖V‖ ≤ C by rwa [hv])
  have j : |1+g ε H E p| ≤ 2 := by linarith [abs_add_le 1 (g ε H E p),abs_one (α := ℝ)]
  have i : |⟪p,V⟫| ≤ ‖p‖ := by simpa [hv] using abs_real_inner_le_norm p V
  have y : |2*(w ε ‖p‖ * ⟪p,V⟫)*(1+g ε H E p)| ≤ 2*(w ε ‖p‖ * ‖p‖)*2 := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg m,abs_of_pos (by norm_num : (0:ℝ)<2)]
    gcongr
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h y)) m).trans ?_
  unfold cost envelope
  set X := C*C*(C*C)+C*(C*C+C*C)
  have t : 0 ≤ X := by unfold X; positivity
  nlinarith [mul_nonneg t (mul_nonneg (sq_nonneg (w ε ‖p‖)) p0.le)]

end PlasmaLean.Circular.Construction.Flow.Persist.Compensated
