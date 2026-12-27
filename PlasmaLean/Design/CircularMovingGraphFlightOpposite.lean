/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Kinetic.FullOrbit
public import PlasmaLean.Theory.Fields.FieldDerivative

/-! # Cubic displacement cancellation for two opposite Lorentz launches -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields
open scoped RealInnerProductSpace

variable {h K a V t : ℝ} {x y v w : ℝ → Space} {B : Space → Space}

private theorem step_length {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u r : ℝ → E} (ht : t ∈ Icc 0 h)
    (d : ∀ t ∈ Icc 0 h, HasDerivAt u (r t) t)
    (b : ∀ t ∈ Icc 0 h, ‖r t‖ ≤ V) : ‖u t - u 0‖ ≤ V*h := by
  have zero := left_mem_Icc.mpr (ht.1.trans ht.2)
  have e := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s hs => (d s hs).differentiableAt)
    (fun s hs => by rw [(d s hs).deriv]; exact b s hs)
    (convex_Icc 0 h) zero ht
  rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg ht.1] at e
  exact e.trans (mul_le_mul_of_nonneg_left ht.2 ((norm_nonneg _).trans (b 0 zero)))

theorem flight_displacement (ht : t ∈ Icc 0 h)
    (dx : ∀ t ∈ Icc 0 h, HasDerivAt x (v t) t)
    (speed : ∀ t ∈ Icc 0 h, ‖v t‖ ≤ V) : ‖x t - x 0‖ ≤ V*h :=
  step_length ht dx speed

theorem flight_speed (ht : t ∈ Icc 0 h)
    (dv : ∀ t ∈ Icc 0 h, HasDerivAt v (a • cross (v t) (B (x t))) t) :
    ‖v t‖ = ‖v 0‖ := by
  have d (s) (hs : s ∈ Icc 0 h) : HasDerivAt (fun r => ‖v r‖^2) 0 s := by
    simpa [real_inner_smul_right,Kinetic.inner_cross_self] using (dv s hs).norm_sq
  have e := step_length (r := fun _ => (0:ℝ)) (V := 0) ht d (by simp)
  rw [zero_mul,norm_le_zero_iff,sub_eq_zero] at e
  nlinarith [norm_nonneg (v t),norm_nonneg (v 0)]

/-- The derivative of squared speed ignores the skew part. Maximizing on
the time interval avoids dividing by a speed which may vanish. -/
private theorem skew_growth {u f g : ℝ → Space} {M : ℝ} (ph : 0 ≤ h)
    (z : u 0 = 0) (du : ∀ t ∈ Icc 0 h, HasDerivAt u (g t + f t) t)
    (skew : ∀ t ∈ Icc 0 h, ⟪u t,g t⟫ = 0)
    (bound : ∀ t ∈ Icc 0 h, ‖f t‖ ≤ M) :
    ∀ t ∈ Icc 0 h, ‖u t‖ ≤ 2*M*h := by
  have c : ContinuousOn u (Icc 0 h) :=
    fun s hs => (du s hs).continuousAt.continuousWithinAt
  obtain ⟨s,hs,top⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ph) c.norm
  have d (r) (hr : r ∈ Icc 0 h) : HasDerivAt (fun t => ‖u t‖^2)
      (2*⟪u r,f r⟫) r := by
    simpa only [inner_add_right,skew r hr,zero_add] using (du r hr).norm_sq
  have m := (norm_nonneg _).trans (bound s hs)
  have b (r) (hr : r ∈ Icc 0 h) : ‖2*⟪u r,f r⟫‖ ≤ 2 * ‖u s‖ * M := by
    rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
      (mul_le_mul (top hr) (bound r hr) (norm_nonneg _) (norm_nonneg _))) (by norm_num)
  have e := step_length hs d b
  rw [z,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),sub_zero,Real.norm_of_nonneg
    (sq_nonneg _)] at e
  intro t ht
  refine (top ht).trans ?_
  rcases (norm_nonneg (u s)).eq_or_lt with eq|lt
  · change ‖u s‖ ≤ _
    rw [← eq]
    positivity
  · apply le_of_mul_le_mul_left _ lt
    linarith


private theorem split_force (v w b c : Space) (a : ℝ) :
    a • cross v b + a • cross w c =
      a • cross (v+w) c + a • cross v (b-c) := by
  change a • crossBilinear v b + a • crossBilinear w c =
    a • crossBilinear (v+w) c + a • crossBilinear v (b-c)
  rw [map_add,add_apply,map_sub,smul_add,smul_sub]
  abel

/-- Opposite launches have a quadratic velocity mismatch independent of the
strength of the common field. The Lipschitz estimate is needed only along
the two trajectories at corresponding times. -/
theorem flight_velocity (ph : 0 ≤ h) (pk : 0 ≤ K) (start : x 0 = y 0)
    (opp : w 0 = -v 0)
    (dx : ∀ t ∈ Icc 0 h, HasDerivAt x (v t) t)
    (dy : ∀ t ∈ Icc 0 h, HasDerivAt y (w t) t)
    (dv : ∀ t ∈ Icc 0 h, HasDerivAt v (a • cross (v t) (B (x t))) t)
    (dw : ∀ t ∈ Icc 0 h, HasDerivAt w (a • cross (w t) (B (y t))) t)
    (sv : ∀ t ∈ Icc 0 h, ‖v t‖ ≤ V) (sw : ∀ t ∈ Icc 0 h, ‖w t‖ ≤ V)
    (lip : ∀ t ∈ Icc 0 h, ‖B (x t) - B (y t)‖ ≤ K * dist (x t) (y t)) :
    ∀ t ∈ Icc 0 h, ‖v t + w t‖ ≤ 4 * |a| * K * V^2 * h^2 := by
  let M := |a| * (V * (K * (V*h + V*h)))
  have ev : 0 ≤ V := (norm_nonneg _).trans (sv 0 (left_mem_Icc.mpr ph))
  have e : 4 * |a| * K * V^2 * h^2 = 2*M*h := by unfold M; ring
  rw [e]
  apply skew_growth (u := fun t => v t + w t)
    (g := fun t => a • cross (v t + w t) (B (y t)))
    (f := fun t => a • cross (v t) (B (x t)-B (y t))) ph (by simp [opp])
  · intro t ht
    rw [← split_force]
    exact (dv t ht).add (dw t ht)
  · intro t _
    rw [real_inner_smul_right,Kinetic.inner_cross_self,mul_zero]
  · intro t ht
    have d : dist (x t) (y t) ≤ V*h+V*h := by
      refine (dist_triangle (x t) (x 0) (y t)).trans (add_le_add ?_ ?_)
      · rw [dist_eq_norm]
        exact flight_displacement ht dx sv
      · rw [start,dist_comm,dist_eq_norm]
        exact flight_displacement ht dy sw
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_cross_le _ _).trans
      (mul_le_mul (sv t ht) ((lip t ht).trans (mul_le_mul_of_nonneg_left d pk))
        (norm_nonneg _) ev)) (abs_nonneg _)

/-- Cubic cancellation in the sum of the two displacements. -/
theorem flight_opposite (ph : 0 ≤ h) (pk : 0 ≤ K) (start : x 0 = y 0)
    (opp : w 0 = -v 0)
    (dx : ∀ t ∈ Icc 0 h, HasDerivAt x (v t) t)
    (dy : ∀ t ∈ Icc 0 h, HasDerivAt y (w t) t)
    (dv : ∀ t ∈ Icc 0 h, HasDerivAt v (a • cross (v t) (B (x t))) t)
    (dw : ∀ t ∈ Icc 0 h, HasDerivAt w (a • cross (w t) (B (y t))) t)
    (sv : ∀ t ∈ Icc 0 h, ‖v t‖ ≤ V) (sw : ∀ t ∈ Icc 0 h, ‖w t‖ ≤ V)
    (lip : ∀ t ∈ Icc 0 h, ‖B (x t) - B (y t)‖ ≤ K * dist (x t) (y t)) :
    ‖(x h - x 0) + (y h - y 0)‖ ≤ 4 * |a| * K * V^2 * h^3 := by
  have b := flight_velocity ph pk start opp dx dy dv dw sv sw lip
  have e := step_length (u := fun t => x t + y t) (right_mem_Icc.mpr ph)
    (fun t ht => (dx t ht).add (dy t ht)) b
  rw [show x h - x 0 + (y h - y 0) = x h + y h - (x 0 + y 0) by abel]
  exact e.trans_eq (by ring)

/-- Only the common initial speed is needed when both equations hold throughout
the time interval. -/
theorem flight_opposite_initial (ph : 0 ≤ h) (pk : 0 ≤ K) (start : x 0 = y 0)
    (opp : w 0 = -v 0)
    (dx : ∀ t ∈ Icc 0 h, HasDerivAt x (v t) t)
    (dy : ∀ t ∈ Icc 0 h, HasDerivAt y (w t) t)
    (dv : ∀ t ∈ Icc 0 h, HasDerivAt v (a • cross (v t) (B (x t))) t)
    (dw : ∀ t ∈ Icc 0 h, HasDerivAt w (a • cross (w t) (B (y t))) t)
    (speed : ‖v 0‖ ≤ V)
    (lip : ∀ t ∈ Icc 0 h, ‖B (x t) - B (y t)‖ ≤ K * dist (x t) (y t)) :
    ‖(x h - x 0) + (y h - y 0)‖ ≤ 4 * |a| * K * V^2 * h^3 := by
  apply flight_opposite ph pk start opp dx dy dv dw _ _ lip
  · intro t ht
    rwa [flight_speed ht dv]
  · intro t ht
    rwa [flight_speed ht dw,opp,norm_neg]

end PlasmaLean.Circular.Construction.Flow.Persist
