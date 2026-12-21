/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Circular.FlowVariation

/-! # Cubic approximation of trajectories from a uniform velocity residual -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.SecondFlow
open Set Filter Real
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem small_term {D : ℝ → E} {T : ℝ} (c : ContinuousOn D (Icc (-T) T))
    (j : ℕ) (hj : 0 < j) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-T) T, ‖e^j • D t‖ < r := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn c
  have cc : Continuous (fun e : ℝ => ‖e^j‖ * M) := by fun_prop
  have ev : ∀ᶠ e in 𝓝 (0:ℝ), ‖e^j‖ * M < r :=
    (cc.continuousAt (x := 0)).eventually (gt_mem_nhds (by simp [zero_pow hj.ne',hr]))
  filter_upwards [ev.filter_mono nhdsWithin_le_nhds] with e he t ht
  rw [norm_smul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hM t ht) (norm_nonneg _)) he

/-- A cubic polynomial in the launch parameter tracks the flow to little-o
of order three if the velocity residual has this order uniformly in time.
No differentiability of the flow with respect to launch data is required. -/
theorem third_orbit {f : ℝ → E → E} {X : ℝ → ℝ → E}
    {D W V dD dW dV : ℝ → E} {K r T : ℝ}
    (hr : 0 < r) (hK : 0 ≤ K)
    (lip : ∀ t ∈ Icc (-T) T, ∀ u ∈ Metric.closedBall (0:E) r,
      ∀ v ∈ Metric.closedBall (0:E) r, ‖f t u - f t v‖ ≤ K * ‖u-v‖)
    (hs : ∀ᶠ e in 𝓝[≠] (0:ℝ), X e 0 = e • D 0 ∧ ∀ t ∈ Icc (-T) T,
      HasDerivAt (X e) (f t (X e t)) t)
    (small : ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-T) T, ‖X e t‖ < δ)
    (dd : ∀ t ∈ Icc (-T) T, HasDerivAt D (dD t) t)
    (hw : W 0 = 0) (dw : ∀ t ∈ Icc (-T) T, HasDerivAt W (dW t) t)
    (hv : V 0 = 0) (dv : ∀ t ∈ Icc (-T) T, HasDerivAt V (dV t) t)
    (ht : ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-T) T,
      ‖(e^3)⁻¹ • (f t (e • D t + e^2 • W t + e^3 • V t) - e • dD t - e^2 • dW t) - dV t‖ < δ)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-T) T,
      ‖(e^3)⁻¹ • (X e t - e • D t - e^2 • W t) - V t‖ < η := by
  have ev : ∀ᶠ c : ℝ in 𝓝[>] 0, gronwallBound 0 K c T < η :=
    ((gronwallBound_continuous_ε 0 K T).continuousAt.continuousWithinAt
      (x := 0)).tendsto.eventually (gt_mem_nhds (by simpa [gronwallBound_ε0_δ0] using hη))
  obtain ⟨c,hc,hcη⟩ := ((eventually_mem_nhdsWithin).and ev).exists
  have h3 : 0 < r/3 := by positivity
  have cd : ContinuousOn D (Icc (-T) T) := fun t h => (dd t h).continuousAt.continuousWithinAt
  have cw : ContinuousOn W (Icc (-T) T) := fun t h => (dw t h).continuousAt.continuousWithinAt
  have cv : ContinuousOn V (Icc (-T) T) := fun t h => (dv t h).continuousAt.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin,hs,small r hr,ht c hc,small_term cd 1 one_pos h3,
    small_term cw 2 (by norm_num) h3,small_term cv 3 (by norm_num) h3]
    with e he hsol hx hres hd hW hV t ht'
  have he3 := pow_ne_zero 3 (show e ≠ 0 from he)
  let Y := fun s => e • D s + e^2 • W s + e^3 • V s
  let Z := fun s => (e^3)⁻¹ • (X e s - e • D s - e^2 • W s) - V s
  let dZ := fun s => (e^3)⁻¹ • (f s (X e s) - e • dD s - e^2 • dW s) - dV s
  have dz : ∀ s ∈ Icc (-T) T, HasDerivAt Z (dZ s) s := by
    intro s h
    exact ((((hsol.2 s h).sub ((dd s h).const_smul e)).sub
      ((dw s h).const_smul (e^2))).const_smul _).sub (dv s h)
  have bd : ∀ s ∈ Icc (-T) T, ‖dZ s‖ ≤ K * ‖Z s‖ + c := by
    intro s h
    have h₁ : X e s ∈ Metric.closedBall (0:E) r := by simpa using (hx s h).le
    have h₂ : Y s ∈ Metric.closedBall (0:E) r := by
      simp only [Y,Metric.mem_closedBall,dist_zero_right]
      rw [pow_one] at hd
      exact (norm_add_le _ _).trans (by
        linarith [norm_add_le (e • D s) (e^2 • W s),hd s h,hW s h,hV s h])
    have hz : Z s = (e^3)⁻¹ • (X e s - Y s) := by
      simp only [Z,Y,sub_add_eq_sub_sub,smul_sub,inv_smul_smul₀ he3]
    have eq : dZ s = (e^3)⁻¹ • (f s (X e s) - f s (Y s)) +
        ((e^3)⁻¹ • (f s (Y s) - e • dD s - e^2 • dW s) - dV s) := by
      simp only [dZ,smul_sub]
      abel
    rw [eq,hz]
    apply (norm_add_le _ _).trans
    refine add_le_add ?_ (hres s h).le
    rw [norm_smul,norm_smul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (lip s h _ h₁ _ h₂) (norm_nonneg _)
  exact (FlowVariation.two_sided hK (show 0 ≤ c from le_of_lt hc) dz
    (by simp [Z,hsol.1,hw,hv]) bd t ht').trans_lt hcη

end PlasmaLean.Circular.SecondFlow
