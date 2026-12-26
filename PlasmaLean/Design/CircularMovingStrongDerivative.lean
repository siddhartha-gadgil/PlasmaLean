/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingWorkDerivative

/-! # From scalar tests on a dense set to strong Hilbert derivatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Filter Topology


open Set Metric
open scoped ContDiff RealInnerProductSpace

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : ι → H} {F : ℕ → ℝ → H}


private theorem dense_norm_control (dense : DenseRange T) {x : H} {K : ℝ} (pK : 0 ≤ K)
    (test : ∀ i, ‖⟪x,T i⟫‖ ≤ K * ‖T i‖) : ‖x‖ ≤ K := by
  have h := dense.induction_on (p := fun y => ‖⟪x,y⟫‖ ≤ K * ‖y‖) x
    (isClosed_le (continuous_const.inner continuous_id).norm
      (continuous_const.mul continuous_id.norm)) test
  by_cases e : x = 0
  · simpa [e] using pK
  rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sq] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr e)

variable (dense : DenseRange T)
    (bd : ∀ n, ∃ C : ℝ, ∀ t ∈ Ioo (-1 : ℝ) 1, ‖F n t‖ ≤ C)
    (d : ∀ n i t, t ∈ Ioo (-1 : ℝ) 1 →
      HasDerivAt (fun z => ⟪F n z,T i⟫) ⟪F (n+1) t,T i⟫ t)
include dense bd d

/-- A uniform second derivative bound gives a quadratic Taylor remainder in
Hilbert norm, although the derivative hypotheses only test a dense set. -/
theorem strong_remainder (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ z ∈ Ioo (-1 : ℝ) 1,
      ‖F n z - F n t - (z-t) • F (n+1) t‖ ≤ C * ‖z-t‖ * ‖z-t‖ := by
  obtain ⟨C,hC⟩ := bd (n+2)
  have pc := (norm_nonneg _).trans (hC 0 (by constructor <;> norm_num))
  refine ⟨C,pc,?_⟩
  intro t ht z hz
  apply dense_norm_control dense (by positivity)
  intro i
  let I := Ioo (-1 : ℝ) 1
  let J := I ∩ closedBall t ‖z-t‖
  have cv : Convex ℝ I := convex_Ioo _ _
  have cj : Convex ℝ J := cv.inter (convex_closedBall _ _)
  have tj : t ∈ J := ⟨ht,mem_closedBall_self (norm_nonneg _)⟩
  have zj : z ∈ J := ⟨hz,mem_closedBall.mpr (by rw [dist_eq_norm])⟩
  have lip (y : ℝ) (hy : y ∈ J) :
      ‖⟪F (n+1) y,T i⟫ - ⟪F (n+1) t,T i⟫‖ ≤ C * ‖T i‖ * ‖z-t‖ := by
    have b (x : ℝ) (hx : x ∈ I) : ‖⟪F (n+2) x,T i⟫‖ ≤ C * ‖T i‖ :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _))
    exact (cv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (d (n+1) i x hx).hasDerivWithinAt) b ht hy.1).trans
      (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using mem_closedBall.mp hy.2)
        (by positivity))
  have diff (y : ℝ) (hy : y ∈ J) :=
    (d n i y hy.1).sub ((hasDerivAt_id' y).mul_const ⟪F (n+1) t,T i⟫)
  simp only [one_mul] at diff
  have r := cj.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy => (diff y hy).hasDerivWithinAt) lip tj zj
  rw [inner_sub_left,inner_sub_left,real_inner_smul_left]
  simp only [Pi.sub_apply] at r
  convert r using 1
  · congr 1
    ring
  · ring

/-- Strong differentiation follows from the uniform quadratic remainder. -/
theorem strong_derivative (n : ℕ) (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (F n) (F (n+1) t) t := by
  obtain ⟨C,_,hC⟩ := strong_remainder dense bd d n
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε pe
  have c : ContinuousAt (fun z => C * ‖z-t‖) t := by fun_prop
  filter_upwards [isOpen_Ioo.mem_nhds ht,c.eventually (gt_mem_nhds
    (show C * ‖t-t‖ < ε by simpa using pe))] with z hz he
  exact (hC t ht z hz).trans (mul_le_mul_of_nonneg_right (le_of_lt he) (norm_nonneg _))

/-- Smoothness on the common open interval, simultaneously for every level. -/
theorem strong_smooth_on (n : ℕ) : ContDiffOn ℝ ∞ (F n) (Ioo (-1 : ℝ) 1) := by
  have diff (m : ℕ) : DifferentiableOn ℝ (F m) (Ioo (-1 : ℝ) 1) :=
    fun t ht => (strong_derivative dense bd d m t ht).differentiableAt.differentiableWithinAt
  rw [contDiffOn_infty]
  intro k
  induction k generalizing n with
  | zero => simpa using (diff n).continuousOn
  | succ k ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨diff n,fun h => by simp at h,?_⟩
    exact (ih (n+1)).congr fun t ht => (strong_derivative dense bd d n t ht).deriv

theorem strong_smooth (n : ℕ) (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ ∞ (F n) t :=
  (strong_smooth_on dense bd d n).contDiffAt (isOpen_Ioo.mem_nhds ht)

theorem strong_iterated_on (n : ℕ) : EqOn (iteratedDeriv n (F 0)) (F n) (Ioo (-1 : ℝ) 1) := by
  induction n with
  | zero => simp [EqOn]
  | succ n ih =>
    intro t ht
    have e : iteratedDeriv n (F 0) =ᶠ[𝓝 t] F n :=
      by filter_upwards [isOpen_Ioo.mem_nhds ht] with _ h using ih h
    rw [iteratedDeriv_succ,e.deriv_eq,(strong_derivative dense bd d n t ht).deriv]

theorem strong_iterated (n : ℕ) : iteratedDeriv n (F 0) 0 = F n 0 :=
  strong_iterated_on dense bd d n (by constructor <;> norm_num)

end PlasmaLean.Circular.Construction.Flow.Persist
