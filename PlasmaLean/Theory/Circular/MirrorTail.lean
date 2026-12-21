/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Circular.Clipped
public import PlasmaLean.Theory.Circular.ShiftedRoot
public import PlasmaLean.Theory.Circular.GapBound

/-! # Uniform control of action differences close to a moving mirror -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Clipped
open Set MeasureTheory Real Filter
open scoped Topology

/-- If both observables change by at most η, the contribution from a
mirror collar is O(η √δ) for small δ. Only the reference gap needs a
slope bound. The other gap may change sign anywhere in the collar. -/
theorem mirror_tail {a b δ η M C : ℝ} {L N G H : ℝ → ℝ}
    (ha : |a-b| ≤ δ) (hc : 0 < C) (hm : 0 ≤ M) (he : 0 ≤ η)
    (hi : IntervalIntegrable (fun t => N t * √(H t) - L t * √(G t)) volume (b-δ) (b+δ))
    (h : ∀ t ∈ Icc (b-δ) (b+δ), C * |t-a| ≤ |G t| ∧ |L t| ≤ M ∧
      √(H t) ≤ M ∧ |N t-L t| ≤ η ∧ |H t-G t| ≤ η) :
    (∫ t in b-δ..b+δ, |N t * √(H t) - L t * √(G t)|) ≤
      M * η * (2 * δ + 4 * √δ / √C) := by
  have hd : 0 ≤ δ := (abs_nonneg _).trans ha
  have hab : b-δ ≤ b+δ := by linarith
  obtain ⟨i,bd⟩ := shifted_root_bound ha
  have k : IntervalIntegrable (fun _ : ℝ => M*η) volume (b-δ) (b+δ) :=
    intervalIntegrable_const
  apply le_trans (intervalIntegral.integral_mono_ae_restrict hab hi.abs
    (k.add (i.const_mul (M*η/√C))) ?_)
  · rw [intervalIntegral.integral_add k (i.const_mul _),intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,smul_eq_mul]
    apply (add_le_add_right (mul_le_mul_of_nonneg_left bd
      (by positivity : 0 ≤ M*η/√C)) _).trans
    exact le_of_eq (by ring)
  · filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (show ∀ᵐ t : ℝ, t ≠ a by simp [ae_iff])] with t ht hn
    obtain ⟨gap,l,n,h₁,h₂⟩ := h t ht
    have hp := mul_pos hc (abs_pos.mpr (sub_ne_zero.mpr hn))
    have nz := abs_pos.mp (hp.trans_le gap)
    have inv := one_div_le_one_div_of_le (sqrt_pos.mpr hp) (sqrt_le_sqrt gap)
    rw [sqrt_mul hc.le,one_div,one_div] at inv
    have root := (sqrt_bound (a := H t) nz).trans
      (mul_le_mul h₂ inv (by positivity) he)
    rw [show N t * √(H t) - L t * √(G t) =
      (N t-L t)*√(H t) + L t*(√(H t)-√(G t)) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact (add_le_add (mul_le_mul h₁ n (sqrt_nonneg _) he)
      (mul_le_mul l root (abs_nonneg _) hm)).trans (le_of_eq (by rw [mul_inv]; ring))

end PlasmaLean.Circular.Clipped
