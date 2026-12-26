/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingDerivativeEquilibrium

/-! # Frequency weights in the double commutator estimate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology
open scoped RealInnerProductSpace


private theorem powers_gap {a b : ℝ} (hb : 0 ≤ b) (le : b ≤ a) (n : ℕ) :
    a^(n+1) - b^(n+1) ≤ ((n+1:ℕ):ℝ) * a^n * (a-b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha := hb.trans le
    calc
      _ = a * (a^(n+1)-b^(n+1)) + b^(n+1) * (a-b) := by ring
      _ ≤ a * (((n+1:ℕ):ℝ) * a^n * (a-b)) + a^(n+1) * (a-b) :=
        add_le_add (mul_le_mul_of_nonneg_left ih ha)
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb le _) (sub_nonneg.mpr le))
      _ = _ := by push_cast; ring

private theorem frequency_weights_le {a b R : ℝ} (hb : 1 ≤ b) (le : b ≤ a)
    (hr : 1 ≤ R) (gap : a-b ≤ R) (n : ℕ) :
    b * (a^(n+1) * Real.sqrt a - b^(n+1) * Real.sqrt b)^2 / (a^(n+1)*b^(n+1)) ≤
      ((n+2:ℕ):ℝ)^2 * (2*R)^(n+2) := by
  have pb : 0 < b := by linarith
  have pa := pb.trans_le le
  have pr : 0 < R := by linarith
  have ratio : a/b ≤ 2*R := by
    rw [div_le_iff₀ pb]
    nlinarith [mul_le_mul_of_nonneg_left hb pr.le]
  let D := a^(n+1) * Real.sqrt a - b^(n+1) * Real.sqrt b
  have pd : 0 ≤ D := sub_nonneg.mpr (mul_le_mul
    (pow_le_pow_left₀ pb.le le _) (Real.sqrt_le_sqrt le) (by positivity) (by positivity))
  have bound : D * Real.sqrt a ≤ ((n+2:ℕ):ℝ) * a^(n+1) * R := by
    have sqb : b ≤ Real.sqrt b * Real.sqrt a := by
      simpa [Real.mul_self_sqrt pb.le] using
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt le) (Real.sqrt_nonneg b)
    calc
      _ = a^(n+2) - b^(n+1) * (Real.sqrt b * Real.sqrt a) := by
        unfold D
        rw [sub_mul,mul_assoc,mul_assoc,Real.mul_self_sqrt pa.le,pow_succ a (n+1)]
      _ ≤ a^(n+2) - b^(n+2) := by
        rw [pow_succ b (n+1)]
        exact sub_le_sub_left (mul_le_mul_of_nonneg_left sqb (by positivity)) _
      _ ≤ _ := (powers_gap pb.le le (n+1)).trans (mul_le_mul_of_nonneg_left gap (by positivity))
  calc
    _ = b * (D * Real.sqrt a)^2 / (a * (a^(n+1)*b^(n+1))) := by
      rw [mul_pow,Real.sq_sqrt pa.le]
      unfold D
      field_simp
    _ ≤ b * (((n+2:ℕ):ℝ) * a^(n+1) * R)^2 / (a * (a^(n+1)*b^(n+1))) := by
      gcongr
    _ = ((n+2:ℕ):ℝ)^2 * (a/b)^n * R^2 := by
      rw [div_pow,pow_succ a n,pow_succ b n]
      field_simp
    _ ≤ ((n+2:ℕ):ℝ)^2 * (2*R)^n * (2*R)^2 := by
      have : R ≤ 2*R := by linarith
      gcongr
    _ = _ := by rw [pow_add,mul_assoc]

theorem frequency_weights {a b R : ℝ} {s : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hr : 1 ≤ R)
    (gap : |a-b| ≤ R) (hs : 2 ≤ s) :
    min a b * (a^(s-1) * Real.sqrt a - b^(s-1) * Real.sqrt b)^2 / (a^(s-1)*b^(s-1)) ≤
      (s:ℝ)^2 * (2*R)^s := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [Nat.add_comm 2 n,show n+2-1 = n+1 by omega]
  rcases le_total b a with le | le
  · rw [min_eq_right le]
    exact frequency_weights_le hb le hr (le_trans (le_abs_self _) gap) n
  · rw [min_eq_left le,sub_sq_comm,mul_comm (a^(n+1)) (b^(n+1))]
    rw [abs_sub_comm] at gap
    exact frequency_weights_le ha le hr (le_trans (le_abs_self _) gap) n

end PlasmaLean.Circular.Construction.Flow.Persist
