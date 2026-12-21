/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Circular.SmoothDivision

/-! # Smooth division by powers of the launch amplitude -/

@[expose] public section
namespace PlasmaLean.Circular
open Filter
open scoped Topology
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Successive division in the first variable converts pointwise vanishing
through degree k into a smooth local factorization near each parameter. -/
theorem smooth_factor_powers (k : ℕ) {f : ℝ × E → F}
    (h : ∀ z : E, ∀ n : ℕ, ContDiffAt ℝ n f (0,z))
    (lim : ∀ z : E, Tendsto (fun e : ℝ => (e^k)⁻¹ • f (e,z)) (𝓝[≠] 0) (𝓝 0)) :
    ∃ R : ℝ × E → F, (∀ z : E, ∀ n : ℕ, ContDiffAt ℝ n R (0,z)) ∧
      ∀ z : E, ∀ᶠ p in 𝓝 ((0:ℝ),z), f p = p.1^(k+1) • R p := by
  induction k using Nat.strong_induction_on generalizing f with
  | ind k ih =>
    have along (z : E) : Tendsto (fun e : ℝ => (e,z)) (𝓝[≠] 0) (𝓝 ((0:ℝ),z)) :=
      (show Tendsto (fun e : ℝ => e) (𝓝[≠] 0) (𝓝 0) from nhdsWithin_le_nhds).prodMk_nhds
        tendsto_const_nhds
    have hz (z : E) : f (0,z) = 0 := by
      have hi : Tendsto (fun e : ℝ => e) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
      have he := (hi.pow k).smul (lim z)
      rw [smul_zero] at he
      apply tendsto_nhds_unique ((h z 0).continuousAt.tendsto.comp (along z))
      apply he.congr'
      filter_upwards [self_mem_nhdsWithin] with e hn
      exact smul_inv_smul₀ (pow_ne_zero k (show e ≠ 0 from hn)) _
    have hd (z : E) := (divide_first (h z)).1
    have eq (z : E) : ∀ᶠ p in 𝓝 ((0:ℝ),z), f p = p.1 • divideFirst f p := by
      filter_upwards [(divide_first (h z)).2] with p hp
      simpa only [hz,sub_zero] using hp
    cases k with
    | zero => exact ⟨divideFirst f,hd,by simpa using eq⟩
    | succ m =>
      have ht (z : E) : Tendsto (fun e : ℝ => (e^m)⁻¹ • divideFirst f (e,z)) (𝓝[≠] 0) (𝓝 0) := by
        apply (lim z).congr'
        filter_upwards [self_mem_nhdsWithin,(along z).eventually (eq z)] with e hn he
        change e ≠ 0 at hn
        rw [he,smul_smul]
        congr 1
        rw [pow_succ,mul_inv,mul_assoc,inv_mul_cancel₀ hn,mul_one]
      obtain ⟨R,hr,he⟩ := ih m (Nat.lt_succ_self _) hd ht
      refine ⟨R,hr,?_⟩
      intro z
      filter_upwards [eq z,he z] with p hp hq
      rw [hp,hq,smul_smul,pow_succ' _ (m+1)]

/-- Smooth fourth-order remainder after removal of a cubic jet. -/
theorem fourth_factor {f : ℝ × E → F}
    (h : ∀ z : E, ∀ n : ℕ, ContDiffAt ℝ n f (0,z))
    (lim : ∀ z : E, Tendsto (fun e : ℝ => (e^3)⁻¹ • f (e,z)) (𝓝[≠] 0) (𝓝 0)) :
    ∃ R : ℝ × E → F, (∀ z : E, ∀ n : ℕ, ContDiffAt ℝ n R (0,z)) ∧
      ∀ z : E, ∀ᶠ p in 𝓝 ((0:ℝ),z), f p = p.1^4 • R p :=
  smooth_factor_powers 3 h lim

end PlasmaLean.Circular
