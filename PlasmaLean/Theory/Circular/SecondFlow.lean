/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Circular.FlowVariation

/-!
# Comparison at the first differing order of two launches

A common initial displacement cancels. Only the difference dynamics must
be consistent to the requested order along the scaled reference. This
includes the quadratic response to a cubic control and the fourth-order
response to a quintic control.
-/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.SecondFlow
open Set Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K T : ℝ} {R R' : ℝ → E} {X Y : ℝ → ℝ → E} {f g : ℝ → E → E}

/-- Difference dynamics relative to the whole background trajectory. -/
def H (f g : ℝ → E → E) (Y : ℝ → ℝ → E) (e t : ℝ) (z : E) :=
  f t (Y e t + z) - g t (Y e t)

/-- A same-launch comparison of arbitrary order on a compact two-sided
time window. No derivative of X or Y in the launch parameter is needed. -/
theorem uniform (j : ℕ) (hT : 0 ≤ T) (hK : 0 ≤ K)
    (h0 : R 0 = 0) (hr : ∀ t ∈ Icc (-T) T, HasDerivAt R (R' t) t)
    (hs : ∀ᶠ e : ℝ in 𝓝 0, X e 0 = Y e 0 ∧ ∀ t ∈ Icc (-T) T,
      HasDerivAt (X e) (f t (X e t)) t ∧ HasDerivAt (Y e) (g t (Y e t)) t ∧
      ‖f t (X e t) - f t (Y e t + e^j • R t)‖ ≤ K * ‖X e t - (Y e t + e^j • R t)‖)
    (hd : ∀ η : ℝ, 0 < η → ∀ᶠ e : ℝ in 𝓝 0, ∀ t ∈ Icc (-T) T,
      ‖H f g Y e t (e^j • R t) - e^j • R' t‖ ≤ η * ‖e‖^j)
    (c : ℝ) (hc : 0 < c) :
    ∀ᶠ e : ℝ in 𝓝 0, ∀ t ∈ Icc (-T) T, ‖X e t - Y e t - e^j • R t‖ ≤ c * ‖e‖^j := by
  let M := gronwallBound 0 K 1 T
  have hm : 0 ≤ M := by
    unfold M
    have he := gronwallBound_mono (δ := 0) (ε := 1) le_rfl zero_le_one hK hT
    simpa only [gronwallBound_x0] using he
  let η := c / (M+1)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [hs,hd η hη] with e hx he
  intro t ht
  have hn := pow_nonneg (norm_nonneg e) j
  have hh := FlowVariation.two_sided (f := fun z => X e z - Y e z - e^j • R z)
    (df := fun z => f z (X e z) - g z (Y e z) - e^j • R' z) hK (mul_nonneg hη.le hn)
    (fun z hz => ((hx.2 z hz).1.sub (hx.2 z hz).2.1).sub ((hr z hz).const_smul (e^j)))
    (by simp [hx.1,h0])
    (fun z hz => (norm_sub_le_norm_sub_add_norm_sub _ (H f g Y e z (e^j • R z)) _).trans
      (add_le_add (by simpa only [H,sub_sub_sub_cancel_right,sub_add_eq_sub_sub]
        using (hx.2 z hz).2.2) (he z hz))) t ht
  apply hh.trans
  have hl : gronwallBound 0 K (η * ‖e‖^j) T = η * M * ‖e‖^j := by
    unfold M
    by_cases h : K = 0
    · simp only [h, gronwallBound_K0]
      ring
    · simp only [gronwallBound_of_K_ne_0 h]
      ring
  rw [hl]
  apply mul_le_mul_of_nonneg_right _ hn
  have eq : η * (M+1) = c := div_mul_cancel₀ c (by positivity)
  linarith


/-- The little-oh estimate yields uniform convergence of the normalized
differences on the punctured launch neighbourhood. -/
theorem quotient {j : ℕ} {S : Set ℝ}
    (h : ∀ c : ℝ, 0 < c → ∀ᶠ e : ℝ in 𝓝 0, ∀ t ∈ S,
      ‖X e t - Y e t - e^j • R t‖ ≤ c * ‖e‖^j) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ e : ℝ in 𝓝[≠] 0, ∀ t ∈ S, ‖(e^j)⁻¹ • (X e t - Y e t) - R t‖ < c := by
  filter_upwards [(h (c/2) (by positivity)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with e he hne
  intro t ht
  have hp : e^j ≠ 0 := pow_ne_zero j (show e ≠ 0 from hne)
  have eq : (e^j)⁻¹ • (X e t - Y e t) - R t =
      (e^j)⁻¹ • (X e t - Y e t - e^j • R t) := by
    simp only [smul_sub, inv_smul_smul₀ hp]
  rw [eq,norm_smul,norm_inv,norm_pow]
  have hy : 0 < ‖e‖^j := by rw [← norm_pow]; exact norm_pos_iff.mpr hp
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (he t ht) (by positivity))
  rw [mul_left_comm, inv_mul_cancel₀ hy.ne', mul_one]
  exact half_lt_self hc

end PlasmaLean.Circular.SecondFlow
