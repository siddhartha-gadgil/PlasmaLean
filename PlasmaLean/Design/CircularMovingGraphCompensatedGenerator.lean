/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCompensatedBounds

/-! # Compensated momentum tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Compensated
open Fields MeasureTheory Set Filter Topology Real Metric Bath
open scoped RealInnerProductSpace

variable {C ε q ν : ℝ} {p E V A : Space} {H : ℝ → ℝ}

theorem g_bound (u : |k ε H ‖p‖| ≤ C) (e : ‖E‖ ≤ C) :
    |g ε H E p| ≤ C^2 * ‖p‖ := by
  have h : 0 ≤ C := (norm_nonneg _).trans e
  change |k ε H ‖p‖ * ⟪p,E⟫| ≤ _
  rw [abs_mul]
  refine (mul_le_mul u (abs_real_inner_le_norm _ _) (abs_nonneg _) h).trans ?_
  rw [sq,mul_assoc,mul_comm C ‖p‖]
  gcongr

theorem dg_bound (p0 : 0 < ‖p‖) (l : ‖p‖ ≤ C)
    (u : |k ε H ‖p‖| ≤ C) (v : |deriv (k ε H) ‖p‖| ≤ C)
    (e : ‖E‖ ≤ C) (a : ‖A‖ ≤ C) (f : ‖V‖ ≤ C) :
    |dg ε H E p A V| ≤ C*C*(C*C) + C*(C*C+C*C) := by
  have h := p0.trans_le l
  have b : |⟪p,V⟫ / ‖p‖| ≤ C := by
    rw [abs_div,abs_of_pos p0,div_le_iff₀ p0,mul_comm C]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left f p0.le)
  have d (x y : Space) (rx : ‖x‖ ≤ C) (ry : ‖y‖ ≤ C) : |⟪x,y⟫| ≤ C*C :=
    (abs_real_inner_le_norm _ _).trans (by gcongr)
  unfold dg
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul]
  exact add_le_add (mul_le_mul (mul_le_mul v b (abs_nonneg _) h.le)
    (d p E l e) (abs_nonneg _) (by positivity))
    (mul_le_mul u ((abs_add_le _ _).trans (add_le_add (d p A l a) (d V E f e)))
      (abs_nonneg _) h.le)

theorem cancelled (p0 : 0 < ‖p‖) (e : ‖E‖ ≤ C) (j : |q| ≤ C)
    (u : |k ε H ‖p‖| ≤ C) (cancel : |q+ν*H ‖p‖| ≤ C*‖p‖) :
    |2*((q+ν*H ‖p‖)+q*g ε H E p)*(w ε ‖p‖ * ⟪p,E⟫)| ≤ 2*(C+C*C^2)*C := by
  have h := (norm_nonneg _).trans e
  have a : |(q+ν*H ‖p‖)+q*g ε H E p| ≤ (C+C*C^2)*‖p‖ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,add_mul,mul_assoc C (C^2)]
    exact add_le_add cancel (mul_le_mul j (g_bound u e) (abs_nonneg _) h)
  have m := wp ε ‖p‖
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg m,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ)≤2))
    (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm p E).trans
      (mul_le_mul_of_nonneg_left e p0.le)) m) (by positivity) (by positivity)) ?_
  convert mul_le_mul_of_nonneg_left (wr ε p0) (show 0 ≤ 2*(C+C*C^2)*C by positivity)
    using 1 <;> ring

def constant (C : ℝ) := C*C*(C*C) + C*(C*C+C*C) + 2*(C+C*C^2)*C

theorem generator_bound (p0 : 0 < ‖p‖) (l : ‖p‖ ≤ C)
    (u : |k ε H ‖p‖| ≤ C) (v : |deriv (k ε H) ‖p‖| ≤ C)
    (e : ‖E‖ ≤ C) (a : ‖A‖ ≤ C) (f : ‖V‖ ≤ C) (j : |q| ≤ C)
    (cancel : |q+ν*H ‖p‖| ≤ C*‖p‖) :
    |w ε ‖p‖ * (dg ε H E p A V -
       2*((q+ν*H ‖p‖)+q*g ε H E p)*(w ε ‖p‖ * ⟪p,E⟫))| ≤ w ε ‖p‖ * constant C := by
  rw [abs_mul,abs_of_nonneg (wp _ _)]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add (dg_bound p0 l u v e a f) (cancelled p0 e j u cancel))) (wp _ _)

end PlasmaLean.Circular.Construction.Flow.Persist.Compensated
