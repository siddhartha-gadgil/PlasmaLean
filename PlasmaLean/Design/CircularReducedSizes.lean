/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJetReduced

/-! # Absorbing fixed constants in the reduced solution bounds -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace CircleEquation

private theorem absorb_low {A H M x : ℝ} (hx : 1 ≤ x) (hm : 0 < M)
    (h : A*H*M ≤ x) : A*(H*(1/x^53)) ≤ (1/x^52)/M := by
  have xp : 0 < x := by linarith
  apply (le_div_iff₀ hm).mpr
  calc
    _ = A*H*M*(1/x^53) := by ring
    _ ≤ x*(1/x^53) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by field_simp

private theorem absorb_high {A H x : ℝ} {i : ℕ} (hx : 1 ≤ x) (hi : i ≤ 6)
    (h : A*H ≤ x) : A*(H*x^3)*x^i ≤ x^10 := by
  have xp : 0 < x := by linarith
  calc
    _ = A*H*(x^3*x^i) := by ring
    _ ≤ x*(x^3*x^i) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = x^(3+i+1) := by rw [pow_succ x (3+i),pow_add x 3 i,mul_comm]
    _ ≤ _ := pow_le_pow_right₀ hx (by omega)

theorem reduced_sizes (K M H τ : ℝ) (_hK : 1 ≤ K) (hM : 1 ≤ M)
    (hH : 1 ≤ H) (_ht : τ ≠ 0) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ {s r μ b : ℝ} {B P D C ξ η : ℝ → ℝ},
      ReducedBounds K M τ s r μ (H*(1/(k:ℝ)^53)) B P D C ξ η b →
      Jet 264 0 k (H*(k:ℝ)^3) B → Jet 264 0 k M P →
      Jet 261 0 k (H*(k:ℝ)^3) D → Jet 261 0 k M C →
      |b| ≤ 1/(k:ℝ)^52 ∧ Jet 0 0 1 ((1/(k:ℝ)^52)/(2*M)) ξ ∧
      Jet 0 0 1 ((1/(k:ℝ)^52)/(2*M)) η ∧ Jet 258 0 k ((k:ℝ)^10) ξ ∧
      Jet 258 0 k ((k:ℝ)^10) η := by
  let R := meanCost K M τ
  let U := normalCost K M R
  let V := fun n => angleCost n K M R
  obtain ⟨N,hN⟩ := exists_nat_gt (max 1 (max (R*H*1) (max (V 0*H*(2*M))
    (max (U*H*(2*M)) (max (V 258*H) (U*H))))))
  refine ⟨N,?_⟩
  intro k hk s r μ b B P D C ξ η a hB hP hD hC
  have bounds := hN.le.trans (show (N:ℝ) ≤ k by exact_mod_cast hk)
  simp only [max_le_iff] at bounds
  obtain ⟨big,off,ang,nor,hi,hj⟩ := bounds
  have mp : 0 < 2*M := by linarith
  have le : H*(1/(k:ℝ)^53) ≤ H*(k:ℝ)^3 := by
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hH)
    exact (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ big)).trans
      (by simpa using one_le_pow₀ big (n := 3))
  obtain ⟨hη,hξ⟩ := a.high 258 k _ big le hB hP hD hC
  refine ⟨a.offset.trans ?_,a.angle.weaken le_rfl le_rfl (absorb_low big mp ang),
    a.normal.weaken le_rfl (by norm_num) (absorb_low big mp nor),
    hξ.weaken big le_rfl (absorb_high big le_rfl hi),
    hη.weaken big (by norm_num) (absorb_high big (by norm_num) hj)⟩
  simpa only [div_one] using absorb_low big zero_lt_one off

end CircleEquation
end PlasmaLean.Circular.Construction.Flow
