/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularDropDifference

/-! # Uniform control of the first derivative near a leading power -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

/-- Choose the step B h with B fixed sufficiently large. Then the
value contribution is small and the top derivative contribution is
one power of h smaller than the comparison scale. -/
theorem tiny_first (k : ℕ) {A ε M ρ : ℝ} (ha : 0 < A) (he : 0 < ε) (hr : 0 < ρ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t ∈ Ioc (h/2) h, ∀ f : ℕ → ℝ → ℝ,
    (∀ j ≤ k+1, ∀ s ∈ Ioc 0 ρ, HasDerivAt (f j) (f (j+1) s) s) →
    (∀ s ∈ Ioc 0 ρ, |f 0 s| ≤ A*h^(k+1)) →
    (∀ s ∈ Ioc 0 ρ, |f (k+1+1) s| ≤ M) →
    |f 1 t| ≤ ε*h^k := by
  obtain ⟨C,hc,step⟩ := finite_difference (k+1)
  let B := 2*C*A/ε
  have bp : 0 < B := by unfold B; positivity
  have small (a b : ℝ) (p : 0 < b) : ∀ᶠ h : ℝ in 𝓝[>] 0, a*h < b := by
    have ct : Continuous (fun h : ℝ => a*h) := by fun_prop
    exact (ct.continuousAt.eventually (gt_mem_nhds (by simpa using p))).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [small (1+((k+1:ℕ):ℝ)*B) ρ hr,small (M*B^(k+1)) (ε/2) (half_pos he),
    self_mem_nhdsWithin] with h bound last ph
  change 0 < h at ph
  intro t ht f der low top
  have inc : Icc t (t+((k+1:ℕ):ℝ)*(B*h)) ⊆ Ioc 0 ρ :=
    Icc_subset_Ioc ((half_pos ph).trans ht.1) (by linarith [ht.2])
  refine (step f t (B*h) (A*h^(k+1)) M (by positivity) (by positivity)
    (fun j hj s hs => der j hj s (inc hs)) (fun s hs => low s (inc hs))
    (fun s hs => top s (inc hs))).trans ?_
  have eq : C*(A*h^(k+1))/(B*h) = ε/2*h^k := by
    unfold B
    rw [pow_succ]
    field_simp
  rw [eq,mul_pow,pow_succ h]
  linarith [mul_le_mul_of_nonneg_right last.le (pow_pos ph k).le]

end PlasmaLean.Circular.CoilControl
