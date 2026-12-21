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

private theorem small_term {P : Type*} [TopologicalSpace P] {S : Set P} {D : P → ℝ → E}
    {T : ℝ} (compact : IsCompact S) (c : ContinuousOn (Function.uncurry D) (S ×ˢ Icc (-T) T))
    (j : ℕ) (hj : 0 < j) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ z ∈ S, ∀ t ∈ Icc (-T) T, ‖e^j • D z t‖ < r := by
  obtain ⟨M,hM⟩ := (compact.prod isCompact_Icc).exists_bound_of_continuousOn c
  have cc : Continuous (fun e : ℝ => ‖e^j‖ * M) := by fun_prop
  have ev : ∀ᶠ e in 𝓝 (0:ℝ), ‖e^j‖ * M < r :=
    (cc.continuousAt (x := 0)).eventually (gt_mem_nhds (by simp [zero_pow hj.ne',hr]))
  filter_upwards [ev.filter_mono nhdsWithin_le_nhds] with e he z hz t ht
  rw [norm_smul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hM (z,t) ⟨hz,ht⟩) (norm_nonneg _)) he

/-- A cubic polynomial in the launch parameter tracks the flow to little-o
of order three if the velocity residual has this order uniformly in time
and over a compact parameter set.
No differentiability of the flow with respect to launch data is required. -/
theorem third_orbit_family {P : Type*} [TopologicalSpace P] {S : Set P}
    {f : ℝ → E → E} {X : P → ℝ → ℝ → E}
    {D W V dD dW dV : P → ℝ → E} {K r T : ℝ}
    (compact : IsCompact S) (hr : 0 < r) (hK : 0 ≤ K)
    (lip : ∀ t ∈ Icc (-T) T, ∀ u ∈ Metric.closedBall (0:E) r,
      ∀ v ∈ Metric.closedBall (0:E) r, ‖f t u - f t v‖ ≤ K * ‖u-v‖)
    (hs : ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ z ∈ S, X z e 0 = e • D z 0 ∧ ∀ t ∈ Icc (-T) T,
      HasDerivAt (X z e) (f t (X z e t)) t)
    (small : ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ z ∈ S, ∀ t ∈ Icc (-T) T, ‖X z e t‖ < δ)
    (dd : ∀ z ∈ S, ∀ t ∈ Icc (-T) T, HasDerivAt (D z) (dD z t) t)
    (hw : ∀ z ∈ S, W z 0 = 0) (dw : ∀ z ∈ S, ∀ t ∈ Icc (-T) T, HasDerivAt (W z) (dW z t) t)
    (hv : ∀ z ∈ S, V z 0 = 0) (dv : ∀ z ∈ S, ∀ t ∈ Icc (-T) T, HasDerivAt (V z) (dV z t) t)
    (cd : ContinuousOn (Function.uncurry D) (S ×ˢ Icc (-T) T))
    (cw : ContinuousOn (Function.uncurry W) (S ×ˢ Icc (-T) T))
    (cv : ContinuousOn (Function.uncurry V) (S ×ˢ Icc (-T) T))
    (ht : ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ z ∈ S, ∀ t ∈ Icc (-T) T,
      ‖(e^3)⁻¹ • (f t (e • D z t + e^2 • W z t + e^3 • V z t) - e • dD z t - e^2 • dW z t) - dV z t‖ < δ)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ z ∈ S, ∀ t ∈ Icc (-T) T,
      ‖(e^3)⁻¹ • (X z e t - e • D z t - e^2 • W z t) - V z t‖ < η := by
  have ev : ∀ᶠ c : ℝ in 𝓝[>] 0, gronwallBound 0 K c T < η :=
    ((gronwallBound_continuous_ε 0 K T).continuousAt.continuousWithinAt
      (x := 0)).tendsto.eventually (gt_mem_nhds (by simpa [gronwallBound_ε0_δ0] using hη))
  obtain ⟨c,hc,hcη⟩ := ((eventually_mem_nhdsWithin).and ev).exists
  have h3 : 0 < r/3 := by positivity
  filter_upwards [self_mem_nhdsWithin,hs,small r hr,ht c hc,small_term compact cd 1 one_pos h3,
    small_term compact cw 2 (by norm_num) h3,small_term compact cv 3 (by norm_num) h3]
    with e he hsol hx hres hd hW hV z hz t ht'
  have he3 := pow_ne_zero 3 (show e ≠ 0 from he)
  specialize hsol z hz
  let Y := fun s => e • D z s + e^2 • W z s + e^3 • V z s
  let Z := fun s => (e^3)⁻¹ • (X z e s - e • D z s - e^2 • W z s) - V z s
  let dZ := fun s => (e^3)⁻¹ • (f s (X z e s) - e • dD z s - e^2 • dW z s) - dV z s
  have dz : ∀ s ∈ Icc (-T) T, HasDerivAt Z (dZ s) s := by
    intro s h
    exact ((((hsol.2 s h).sub ((dd z hz s h).const_smul e)).sub
      ((dw z hz s h).const_smul (e^2))).const_smul _).sub (dv z hz s h)
  have bd : ∀ s ∈ Icc (-T) T, ‖dZ s‖ ≤ K * ‖Z s‖ + c := by
    intro s h
    have h₁ : X z e s ∈ Metric.closedBall (0:E) r := by simpa using (hx z hz s h).le
    have h₂ : Y s ∈ Metric.closedBall (0:E) r := by
      simp only [Y,Metric.mem_closedBall,dist_zero_right]
      rw [pow_one] at hd
      exact (norm_add_le _ _).trans (by
        linarith [norm_add_le (e • D z s) (e^2 • W z s),hd z hz s h,hW z hz s h,hV z hz s h])
    have hz' : Z s = (e^3)⁻¹ • (X z e s - Y s) := by
      simp only [Z,Y,sub_add_eq_sub_sub,smul_sub,inv_smul_smul₀ he3]
    have eq : dZ s = (e^3)⁻¹ • (f s (X z e s) - f s (Y s)) +
        ((e^3)⁻¹ • (f s (Y s) - e • dD z s - e^2 • dW z s) - dV z s) := by
      simp only [dZ,smul_sub]
      abel
    rw [eq,hz']
    apply (norm_add_le _ _).trans
    refine add_le_add ?_ (hres z hz s h).le
    rw [norm_smul,norm_smul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (lip s h _ h₁ _ h₂) (norm_nonneg _)
  exact (FlowVariation.two_sided hK (show 0 ≤ c from le_of_lt hc) dz
    (by simp [Z,hsol.1,hw z hz,hv z hz]) bd t ht').trans_lt hcη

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
  have cd : ContinuousOn D (Icc (-T) T) := fun t h => (dd t h).continuousAt.continuousWithinAt
  have cw : ContinuousOn W (Icc (-T) T) := fun t h => (dw t h).continuousAt.continuousWithinAt
  have cv : ContinuousOn V (Icc (-T) T) := fun t h => (dv t h).continuousAt.continuousWithinAt
  have est := third_orbit_family (S := (Set.univ : Set Unit)) (f := f)
    (X := fun _ => X) (D := fun _ => D) (W := fun _ => W) (V := fun _ => V)
    (dD := fun _ => dD) (dW := fun _ => dW) (dV := fun _ => dV) isCompact_univ hr hK lip
    (hs.mono fun _ he _ _ => he) (fun δ hδ => (small δ hδ).mono fun _ he _ _ => he)
    (fun _ _ => dd) (fun _ _ => hw) (fun _ _ => dw) (fun _ _ => hv) (fun _ _ => dv)
    (cd.comp continuous_snd.continuousOn (fun _ h => h.2))
    (cw.comp continuous_snd.continuousOn (fun _ h => h.2))
    (cv.comp continuous_snd.continuousOn (fun _ h => h.2))
    (fun δ hδ => (ht δ hδ).mono fun _ he _ _ => he) η hη
  exact est.mono fun _ he => he () (mem_univ _)

end PlasmaLean.Circular.SecondFlow
