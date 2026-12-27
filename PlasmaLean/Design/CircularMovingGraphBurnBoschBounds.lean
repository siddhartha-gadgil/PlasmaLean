/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnBoschFactors

/-! # Cross-section enclosures uniform in mass and energy -/

@[expose] public section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Bosch
open Real Set


/-- Bound 34.3827 divided by the square root of the energy, in units of 10⁻⁶. -/
lemma gamow_lo {j a : ℕ} {E : ℝ} (pe : 0 < E) (hj : E ≤ node j)
    (h : a^2 * j ≤ 16 * 34382700^2) :
    (a:ℝ)/1000000 ≤ gamow E := by
  rw [gamow, le_div_iff₀ (Real.sqrt_pos.mpr pe)]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow, Real.sq_sqrt pe.le]
  refine (mul_le_mul_of_nonneg_left hj (sq_nonneg ((a:ℝ)/1000000))).trans ?_
  have eq : (a:ℝ)^2 * j ≤ 16 * 34382700^2 := by exact_mod_cast h
  unfold node
  linarith

lemma gamow_hi {i b : ℕ} {E : ℝ} (pe : 0 < E) (hi : node i ≤ E)
    (h : 16 * 34382700^2 ≤ b^2 * i) :
    gamow E ≤ (b:ℝ)/1000000 := by
  rw [gamow, div_le_iff₀ (Real.sqrt_pos.mpr pe)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt pe.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (sq_nonneg ((b:ℝ)/1000000)))
  have eq : 16 * (34382700:ℝ)^2 ≤ (b:ℝ)^2 * i := by exact_mod_cast h
  unfold node
  linarith

def kernelLo (i b : ℕ) :=
  (baseK 52000 2005 i (i+1)).times ((expLo b 1000000).power 2)

def kernelHi (i a : ℕ) :=
  (baseK 52002 2001 (i+1) i).times ((expHi a 1000000).power 2)

lemma k_lo_pos {i b : ℕ} (hd : 0 < den (i+1) i) : 0 < (kernelLo i b).d :=
  Nat.mul_pos (by unfold baseK; dsimp; positivity) (pow_pos (expLo_pos (by norm_num)) _)

lemma k_hi_pos {i a : ℕ} (hi : 0 < i) (hd : 0 < den i (i+1)) : 0 < (kernelHi i a).d :=
  Nat.mul_pos (by unfold baseK; dsimp; positivity) (pow_pos (expHi_pos (by norm_num)) _)

def expOk (i a b : ℕ) : Bool :=
  Nat.ble a 32000000 && Nat.ble b 32000000 &&
  Nat.ble (a^2*(i+1)) (16*34382700^2) && Nat.ble (16*34382700^2) (b^2*i)

lemma exp_factors {i a b : ℕ} {E : ℝ} (pi : 0 < i)
    (he : E ∈ Icc (node i) (node (i+1))) (h : expOk i a b = true) :
    exp (-gamow E) ∈ Icc (expLo b 1000000).value (expHi a 1000000).value := by
  simp only [expOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨u,v⟩,l⟩,r⟩ := h
  have pe := (node_pos pi).trans_le he.1
  have hl := gamow_lo pe he.2 (a := a) (Nat.le_of_ble_eq_true l)
  have hu := gamow_hi pe he.1 (b := b) (Nat.le_of_ble_eq_true r)
  have el := (exp_interval (x := b) (y := 1000000) (by norm_num)
      (Nat.le_of_ble_eq_true v)).1
  have eu := (exp_interval (x := a) (y := 1000000) (by norm_num)
      (Nat.le_of_ble_eq_true u)).2
  push_cast at el eu
  exact ⟨el.trans (exp_le_exp.mpr (neg_le_neg hu)),
    (exp_le_exp.mpr (neg_le_neg hl)).trans eu⟩

lemma den_point {i : ℕ} {E : ℝ} (pi : 0 < i)
    (he : E ∈ Icc (node i) (node (i+1))) (hd : 0 < den i (i+1)) :
    0 < denominator E E :=
  (den_pos hd).trans_le (den_mono (node_pos pi).le he.1 ((node_pos pi).le.trans he.1) he.2)

theorem kernel_sq_bounds {i a b : ℕ} {c u E : ℝ}
    (pi : 0 < i) (hl : 0 < den (i+1) i) (hu : 0 < den i (i+1))
    (hc : c ∈ Icc 52000 52002) (hm : u ∈ Icc 2001 2005)
    (he : E ∈ Icc (node i) (node (i+1))) (hg : expOk i a b = true) :
    raw c u E ^ 2 ∈ Icc (kernelLo i b).value (kernelHi i a).value := by
  have eg := exp_factors pi he hg
  have pt := node_pos pi
  have pe := pt.trans_le he.1
  have pm : 0 < u := by linarith [hm.1]
  have pc : 0 ≤ c := by linarith [hc.1]
  rw [raw_square c pm pe.le]
  unfold kernelLo kernelHi
  rw [Ratio.times_val, Ratio.power_val, Ratio.times_val, Ratio.power_val]
  refine ⟨mul_le_mul ?_ (pow_le_pow_left₀ (Ratio.nonneg _) eg.1 _)
    (sq_nonneg _) (by unfold prefK; positivity),
    mul_le_mul ?_ (pow_le_pow_left₀ (Real.exp_pos _).le eg.2 _)
      (sq_nonneg _) (Ratio.nonneg _)⟩
  · rw [baseK_val _ _ hl]
    push_cast
    exact prefK_mono (by norm_num) hc.1 pm hm.2 pt he.1 pe he.2 (den_point pi he hu)
  · rw [baseK_val _ _ hu]
    push_cast
    exact prefK_mono pc hc.2 (by norm_num) hm.1 pe he.2 pt he.1 (den_pos hu)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Bosch
