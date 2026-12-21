/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Circular.MovingDerivative
public import PlasmaLean.Theory.Circular.SecondFlow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Transfer a leading field difference to the leading orbit difference -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.SecondFlow
open Set Filter Real
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem small_gronwall (T K : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ gronwallBound 0 K (c+c) T < η := by
  have hc := gronwallBound_continuous_ε 0 K T
  have he : Continuous (fun c : ℝ => gronwallBound 0 K (c+c) T) :=
    hc.comp (continuous_id.add continuous_id)
  have h : ∀ᶠ c : ℝ in 𝓝[>] 0, gronwallBound 0 K (c+c) T < η :=
    (he.continuousAt.continuousWithinAt (x := 0)).tendsto.eventually
      (gt_mem_nhds (by simpa [gronwallBound_ε0_δ0] using hη))
  exact ((eventually_mem_nhdsWithin).and h).exists

private theorem perturbed_small {Y : ℝ → ℝ → E} {V : ℝ → E} {S : Set ℝ}
    (j : ℕ) (hj : 0 < j) (compact : IsCompact S) (cv : ContinuousOn V S)
    (sm : ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ S, ‖Y e t‖ < δ)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ S, ‖Y e t + e^j • V t‖ < δ ∧ ‖Y e t‖ < δ := by
  obtain ⟨M,hM⟩ := compact.exists_bound_of_continuousOn cv
  have cc : Continuous (fun e : ℝ => ‖e^j‖ * M) := by fun_prop
  have ev : ∀ᶠ e in 𝓝 (0:ℝ), ‖e^j‖ * M < δ/2 :=
    (cc.continuousAt (x := 0)).eventually (gt_mem_nhds (by simp [zero_pow hj.ne',hδ]))
  filter_upwards [sm (δ/2) (half_pos hδ), ev.filter_mono nhdsWithin_le_nhds] with e hy he t ht
  have hv : ‖e^j • V t‖ < δ/2 := by
    rw [norm_smul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hM t ht) (norm_nonneg _)) he
  exact ⟨lt_of_le_of_lt (norm_add_le _ _) (by linarith [hy t ht]), by linarith [hy t ht]⟩

private theorem scaled_bound {x y v a b c d u p : E} {K q h : ℝ}
    (hq : q ≠ 0)
    (lip : ‖a-b‖ ≤ K * ‖x-(y+q • v)‖)
    (hd : ‖q⁻¹ • (b-c)-u‖ < h) (hp : ‖q⁻¹ • (c-d)-p‖ < h) :
    ‖q⁻¹ • (a-d) - (u+p)‖ ≤ K * ‖q⁻¹ • (x-y)-v‖ + (h+h) := by
  have first : ‖q⁻¹ • (a-b)‖ ≤ K * ‖q⁻¹ • (x-y)-v‖ := by
    have he : q⁻¹ • (x-y)-v = q⁻¹ • (x-(y+q • v)) := by
      simp only [smul_sub,inv_smul_smul₀ hq,sub_add_eq_sub_sub]
    rw [he,norm_smul,norm_smul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left lip (norm_nonneg _)
  rw [show q⁻¹ • (a-d) - (u+p) =
    q⁻¹ • (a-b) + ((q⁻¹ • (b-c)-u) + (q⁻¹ • (c-d)-p)) by
      simp only [smul_sub]; abel]
  exact (norm_add_le ..).trans (add_le_add first
    ((norm_add_le ..).trans (add_le_add hd.le hp.le)))

/-- If the field difference on the background trajectory has order j
with leading source P, the orbit difference has the same expansion with
coefficient V solving the forced linearized equation. Only positive
orders are needed, with either sign of the launch parameter allowed. -/
theorem forced_difference {f g : ℝ → E → E} {X Y : ℝ → ℝ → E} {V P : ℝ → E} {K r T : ℝ}
    (j : ℕ) (hj : 0 < j) (hr : 0 < r) (hK : 0 ≤ K)
    (smooth : ∀ t ∈ Icc (-T) T, ContDiffAt ℝ 1 (Function.uncurry f) (t,0))
    (lip : ∀ t ∈ Icc (-T) T, ∀ u ∈ Metric.closedBall (0:E) r,
      ∀ v ∈ Metric.closedBall (0:E) r, ‖f t u - f t v‖ ≤ K * ‖u-v‖)
    (hs : ∀ᶠ e in 𝓝[≠] (0:ℝ), X e 0 = Y e 0 ∧ ∀ t ∈ Icc (-T) T,
      HasDerivAt (X e) (f t (X e t)) t ∧ HasDerivAt (Y e) (g t (Y e t)) t)
    (small : ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-T) T,
      ‖X e t‖ < δ ∧ ‖Y e t‖ < δ)
    (h0 : V 0 = 0)
    (hv : ∀ t ∈ Icc (-T) T, HasDerivAt V
      (fderiv ℝ (Function.uncurry f) (t,0) (0,V t) + P t) t)
    (hp : ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-T) T,
      ‖(e^j)⁻¹ • (f t (Y e t) - g t (Y e t)) - P t‖ < δ)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-T) T, ‖(e^j)⁻¹ • (X e t - Y e t) - V t‖ < η := by
  obtain ⟨c,hc,hcη⟩ := small_gronwall T K hη
  have cv : ContinuousOn V (Icc (-T) T) := fun t ht => (hv t ht).continuousAt.continuousWithinAt
  let Z := fun (e t : ℝ) => Y e t + e^j • V t
  have sm := perturbed_small (Y := Y) j hj isCompact_Icc cv
    (fun δ hδ => (small δ hδ).mono fun e he t ht => (he t ht).2)
  have hd := FlowVariation.moving_derivative (X := Z) (Y := Y) j isCompact_Icc smooth cv sm
    (fun δ hδ => by
      filter_upwards [self_mem_nhdsWithin] with e he t _
      have hq := pow_ne_zero j (show e ≠ 0 from he)
      simpa [Z,inv_smul_smul₀ hq] using hδ) c hc
  filter_upwards [self_mem_nhdsWithin,hs,small r hr,sm r hr,hd,hp c hc]
    with e he hs' hxy hzy hd' hp' t ht
  have hq := pow_ne_zero j (show e ≠ 0 from he)
  let W := fun z => (e^j)⁻¹ • (X e z - Y e z) - V z
  let dW := fun z => (e^j)⁻¹ • (f z (X e z) - g z (Y e z)) -
    (fderiv ℝ (Function.uncurry f) (z,0) (0,V z) + P z)
  have hw : ∀ z ∈ Icc (-T) T, HasDerivAt W (dW z) z := by
    intro z hz
    exact (((hs'.2 z hz).1.sub (hs'.2 z hz).2).const_smul _).sub (hv z hz)
  have hb : ∀ z ∈ Icc (-T) T, ‖dW z‖ ≤ K * ‖W z‖ + (c+c) := by
    intro z hz
    have h1 : X e z ∈ Metric.closedBall (0:E) r := by simpa using (hxy z hz).1.le
    have h2 : Z e z ∈ Metric.closedBall (0:E) r := by simpa [Z] using (hzy z hz).1.le
    exact scaled_bound hq (lip z hz _ h1 _ h2) (hd' z hz) (hp' z hz)
  exact (FlowVariation.two_sided hK (add_nonneg hc.le hc.le) hw
    (by simp [W,hs'.1,h0]) hb t ht).trans_lt hcη

end PlasmaLean.Circular.SecondFlow
