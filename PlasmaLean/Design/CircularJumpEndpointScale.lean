/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJumpAngleConstruction

/-! # Rescaling the pressure jumps near the endpoint -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open Metric Filter Topology

theorem endpoint_scale {P H L M Δ : ℝ} (ph : H < P) (pl : 0 < L) (ml : M < L)
    (pd : 0 < Δ) : ∃ ε : ℝ, 0 < ε ∧ ∀ Q : ℝ, H < Q → Q-H < ε → Q < P ∧
      ∃ l D : ℝ, 0 < l ∧ M < l ∧ l ≤ L ∧ D < H ∧ H-D < Δ ∧
        l^2*(P-H) = L^2*(P-Q) ∧ l^2*(H-D) = L^2*(Q-H) := by
  let f := fun Q : ℝ => L * √((P-Q)/(P-H))
  let g := fun Q : ℝ => L^2*(Q-H)/(f Q)^2
  have pp := sub_pos.mpr ph
  have cf : Continuous f := by unfold f; fun_prop
  have base : f H = L := by simp [f,pp.ne']
  have cg : ContinuousAt g H := by
    apply ContinuousAt.div (by fun_prop) (cf.continuousAt.pow 2)
    change (f H)^2 ≠ 0
    rw [base]
    positivity
  have bound : ∀ᶠ Q in 𝓝 H, Q < P ∧ 0 < f Q ∧ M < f Q ∧ g Q < Δ :=
    (gt_mem_nhds ph).and ((cf.continuousAt.eventually (lt_mem_nhds (by rwa [base] : 0 < f H))).and
      ((cf.continuousAt.eventually (lt_mem_nhds (by rwa [base] : M < f H))).and
        (cg.eventually (gt_mem_nhds (by simpa [g] using pd)))))
  obtain ⟨ε,pe,ok⟩ := Metric.eventually_nhds_iff.mp bound
  refine ⟨ε,pe,?_⟩
  intro Q hq small
  obtain ⟨qp,pos,large,tiny⟩ := ok (y := Q) (by rwa [Real.dist_eq,abs_of_pos (sub_pos.mpr hq)])
  have e : (f Q)^2*(P-H) = L^2*(P-Q) := by
    unfold f
    rw [mul_pow,Real.sq_sqrt (div_nonneg (sub_nonneg.mpr qp.le) pp.le),mul_assoc,
      div_mul_cancel₀ _ pp.ne']
  refine ⟨qp,f Q,H-g Q,pos,large,?_,sub_lt_self _ ?_,?_,e,?_⟩
  · have b : (f Q)^2 ≤ L^2 := by
      apply le_of_mul_le_mul_right _ pp
      rw [e]
      exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    nlinarith
  · exact div_pos (mul_pos (pow_pos pl 2) (sub_pos.mpr hq)) (pow_pos pos 2)
  · rwa [sub_sub_cancel]
  · rw [sub_sub_cancel]
    exact mul_div_cancel₀ _ (pow_ne_zero 2 pos.ne')

end Persist

end PlasmaLean.Circular.Construction.Flow
