/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! # Long fixed-time trajectories in a small tube around a stationary line

Radially clamp the input of the vector field to get a globally Lipschitz,
bounded field. Uniform dependence on initial data in the Picard construction
keeps small launches inside the original tube on the entire time interval.
-/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.TubeFlow

open Set Metric Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ}

/-- Radial projection to the closed ball of radius r. -/
def clamp (r : ℝ) (x : E) : E := (r / max r ‖x‖) • x

/-- Within the closed ball the projection is the identity. -/
theorem clamp_eq (hr : 0 < r) {x : E} (hx : ‖x‖ ≤ r) : clamp r x = x := by
  rw [clamp, max_eq_left hx, div_self hr.ne', one_smul]

/-- Every projected vector lies in the closed ball. -/
theorem clamp_mem (hr : 0 < r) (x : E) : clamp r x ∈ closedBall (0:E) r := by
  rw [mem_closedBall, dist_zero_right, clamp, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), div_mul_eq_mul_div]
  exact (div_le_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le)


private theorem scaled (hr : 0 < r) (x : E) :
    max r ‖x‖ • clamp r x = r • x := by
  rw [clamp, smul_smul, mul_div_cancel₀ _ (by positivity : max r ‖x‖ ≠ 0)]

/-- The radial projection is 2-Lipschitz in any real normed space. -/
theorem clamp_lip (hr : 0 < r) : LipschitzWith 2 (clamp r : E → E) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  have hy : ‖clamp r y‖ ≤ r := by simpa using clamp_mem hr y
  have hxy : |max r ‖y‖ - max r ‖x‖| ≤ ‖x - y‖ := by
    rw [abs_sub_comm, max_comm r ‖x‖, max_comm r ‖y‖]
    exact (abs_max_sub_max_le_abs _ _ _).trans (abs_norm_sub_norm_le _ _)
  have h : max r ‖x‖ • (clamp r x - clamp r y) =
      r • (x-y) + (max r ‖y‖ - max r ‖x‖) • clamp r y := by
    rw [smul_sub, scaled hr, smul_sub, sub_smul, scaled hr]
    abel
  have b := norm_add_le (r • (x-y)) ((max r ‖y‖ - max r ‖x‖) • clamp r y)
  rw [← h, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity), Real.norm_eq_abs, abs_of_pos hr, Real.norm_eq_abs] at b
  apply le_of_mul_le_mul_left _ (show 0 < max r ‖x‖ by positivity)
  norm_num
  nlinarith [mul_le_mul hxy hy (norm_nonneg _) (norm_nonneg _),
    mul_le_mul_of_nonneg_right (le_max_left r ‖x‖) (norm_nonneg (x-y))]

variable [CompleteSpace E] {T : ℝ} {K : NNReal} {f : ℝ → E → E}

/-- Existence on an arbitrary fixed interval around zero, with the solution
remaining in the specified ball. The hypotheses have a unit time buffer
to obtain unrestricted derivatives even at the interval endpoints. -/
theorem small_family (hT : 0 ≤ T) (hr : 0 < r)
    (h0 : ∀ t ∈ Icc (-T-1) (T+1), f t 0 = 0)
    (hc : ∀ x ∈ closedBall (0:E) r, ContinuousOn (fun t => f t x) (Icc (-T-1) (T+1)))
    (hl : ∀ t ∈ Icc (-T-1) (T+1), LipschitzOnWith K (f t) (closedBall (0:E) r)) :
    ∃ (α : E → ℝ → E) (C : NNReal), ∀ᶠ z in 𝓝 (0:E), α z 0 = z ∧
      ∀ t ∈ Icc (-T) T, ‖α z t‖ ≤ C * ‖z‖ ∧ ‖α z t‖ ≤ r ∧
        HasDerivAt (α z) (f t (α z t)) t ∧
        LipschitzOnWith C (fun y => α y t) (closedBall 0 1) := by
  let g (t : ℝ) (x : E) := f t (clamp r x)
  let J := Icc (-T-1) (T+1)
  have hg (t : ℝ) (ht : t ∈ J) : LipschitzWith (K * 2) (g t) := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro x y
    rw [NNReal.coe_mul, mul_assoc]
    exact ((hl t ht).norm_sub_le (clamp_mem hr x) (clamp_mem hr y)).trans
      (mul_le_mul_of_nonneg_left ((clamp_lip hr).norm_sub_le x y) K.coe_nonneg)
  have hz (t : ℝ) (ht : t ∈ J) : g t 0 = 0 := by
    unfold g
    rw [clamp_eq hr (by simp [hr.le]), h0 t ht]
  let L : NNReal := ⟨K * r, by positivity⟩
  let a : NNReal := ⟨L * (T+1) + 1, by positivity⟩
  have hmid : (0:ℝ) ∈ Ioo (-T-1) (T+1) := ⟨by linarith, by linarith⟩
  let t₀ : J := ⟨0,Ioo_subset_Icc_self hmid⟩
  have hp : IsPicardLindelof g t₀ (0:E) a 1 L (K*2) := by
    refine ⟨fun t ht => (hg t ht).lipschitzOnWith, fun x _ => hc _ (clamp_mem hr x), ?_, ?_⟩
    · intro t ht x _
      have hb := (hl t ht).norm_sub_le (clamp_mem hr x) (mem_closedBall_self hr.le)
      rw [h0 t ht, sub_zero, sub_zero] at hb
      exact hb.trans (mul_le_mul_of_nonneg_left
        (by simpa using clamp_mem hr x : ‖clamp r x‖ ≤ r) K.coe_nonneg)
    · simp [a, t₀]
      rw [add_comm (1:ℝ) T, max_self]
      change (L:ℝ) * (T+1) ≤ (L:ℝ) * (T+1) + 1 - 1
      linarith
  obtain ⟨α,hα,C,hC⟩ := hp.exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith
  have hzero : (0:E) ∈ closedBall 0 ((1:NNReal):ℝ) := mem_closedBall_self (by simp)
  have hfix : EqOn (α 0) (fun _ => 0) J := by
    apply ODE_solution_unique_of_mem_Icc
      (v := g) (s := fun _ => univ) (fun t ht => (hg t (Ioo_subset_Icc_self ht)).lipschitzOnWith)
      hmid _ _ (fun _ _ => mem_univ _) continuousOn_const _ (fun _ _ => mem_univ _) (hα 0 hzero).1
    · exact fun t ht => ((hα 0 hzero).2 t ht).continuousWithinAt
    · exact fun t ht => ((hα 0 hzero).2 t (Ioo_subset_Icc_self ht)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)
    · intro t ht
      rw [hz t (Ioo_subset_Icc_self ht)]
      exact hasDerivAt_const _ _
  have hsmall : ∀ᶠ z : E in 𝓝 0, (C:ℝ) * ‖z‖ < r :=
    (continuousAt_const.mul continuousAt_id.norm).eventually (gt_mem_nhds (by simpa using hr))
  refine ⟨α,C,?_⟩
  filter_upwards [hsmall,closedBall_mem_nhds (0:E) (by simp : 0 < ((1:NNReal):ℝ))]
    with z hsz hz'
  refine ⟨(hα z hz').1, ?_⟩
  intro t ht
  have ht' : t ∈ Ioo (-T-1) (T+1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have htj := Ioo_subset_Icc_self ht'
  have hb := (hC t htj).norm_sub_le hz' hzero
  rw [hfix htj, sub_zero, sub_zero] at hb
  have hnr := hb.trans hsz.le
  have hd := ((hα z hz').2 t htj).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)
  unfold g at hd
  rw [clamp_eq hr hnr] at hd
  exact ⟨hb,hnr,hd,by simpa using hC t htj⟩

/-- Existence on an arbitrary fixed interval around zero, with the solution
remaining in the specified ball. The hypotheses have a unit time buffer
to obtain unrestricted derivatives even at the interval endpoints. -/
theorem small_trajectories (hT : 0 ≤ T) (hr : 0 < r)
    (h0 : ∀ t ∈ Icc (-T-1) (T+1), f t 0 = 0)
    (hc : ∀ x ∈ closedBall (0:E) r, ContinuousOn (fun t => f t x) (Icc (-T-1) (T+1)))
    (hl : ∀ t ∈ Icc (-T-1) (T+1), LipschitzOnWith K (f t) (closedBall (0:E) r)) :
    ∀ᶠ z in 𝓝 (0:E), ∃ u : ℝ → E, u 0 = z ∧
      ∀ t ∈ Icc (-T) T, ‖u t‖ ≤ r ∧ HasDerivAt u (f t (u t)) t := by
  obtain ⟨α,C,h⟩ := small_family hT hr h0 hc hl
  filter_upwards [h] with z hz
  exact ⟨α z,hz.1,fun t ht => ⟨(hz.2 t ht).2.1,(hz.2 t ht).2.2.1⟩⟩

omit [CompleteSpace E] in
/-- Initial-data comparison at a positive time. It suffices to have the
Lipschitz estimate along the given pair of trajectories. -/
theorem pair_bound {u v du dv : ℝ → E} (hT : 0 ≤ T)
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (du t) t)
    (hv : ∀ t ∈ Icc 0 T, HasDerivAt v (dv t) t)
    (hl : ∀ t ∈ Icc 0 T, ‖du t - dv t‖ ≤ K * ‖u t - v t‖) :
    ‖u T - v T‖ ≤ ‖u 0 - v 0‖ * Real.exp (K * T) := by
  have h t (ht : t ∈ Icc 0 T) := (hu t ht).sub (hv t ht)
  have hG := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := u-v) (f' := du-dv) (δ := ‖u 0 - v 0‖) (K := K) (ε := 0)
    (a := 0) (b := T)
    (fun t ht => (h t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    le_rfl (fun t ht => by rw [add_zero]; exact hl t (Ico_subset_Icc_self ht))
    T ⟨hT,le_rfl⟩
  rwa [gronwallBound_ε0, sub_zero] at hG

end PlasmaLean.Circular.TubeFlow
