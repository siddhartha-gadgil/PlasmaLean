/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnBoschBounds

/-! # An integer certificate for one relative-energy panel -/

@[expose] public section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Bosch
open Real Set


/-- Endpoints for the Gamow argument (scale 10⁶), relative kernel and
thermal density (both scale 10¹⁰). -/
structure Box where
  a : ℕ
  b : ℕ
  l : ℕ
  u : ℕ
  w : ℕ
  z : ℕ

/-- Every condition is a closed comparison of nonnegative integers. -/
def check (i : ℕ) (p : Box) : Bool :=
  Nat.ble 1 (den (i+1) i) && Nat.ble 1 (den i (i+1)) &&
  expOk i p.a p.b &&
  (Ratio.power (digit p.l) 2).le (kernelLo i p.b) &&
  (kernelHi i p.a).le (Ratio.power (digit p.u) 2) &&
  (Ratio.power (digit p.w) 2).le (weightLo i) &&
  (weightHi i).le (Ratio.power (digit p.z) 2) &&
  (Nat.ble p.l 0 || (Nat.ble 144 i && Nat.ble i 1295)) &&
  Nat.ble p.u 169000000000

/-- A relative-energy gate, independent of the two incident cutoffs. -/
structure Gate (h : ℝ → ℝ) : Prop where
  continuous : Continuous h
  range : ∀ E, h E ∈ Icc 0 1
  plateau : ∀ E ∈ Icc (9:ℝ) 81, h E = 1
  off : ∀ E ∉ Ioo (8:ℝ) 90, h E = 0

noncomputable def rate (h : ℝ → ℝ) (c u E : ℝ) := h E * raw c u E

theorem check_sound {h : ℝ → ℝ} {i : ℕ} {p : Box} {c u T E : ℝ}
    (gate : Gate h) (hc : c ∈ Icc 52000 52002) (hm : u ∈ Icc 2001 2005)
    (ht : T ∈ Icc 15 15.01) (hi : i ∈ Finset.Ico 128 1440)
    (he : E ∈ Icc (node i) (node (i+1))) (hp : check i p = true) :
    0 < denominator E E ∧ rate h c u E ∈ Icc (out p.l) (out p.u) ∧
      out p.u ≤ 16.9 ∧ gammaWeight (E/T)/T ∈ Icc (out p.w) (out p.z) := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true] at hp
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨d1,d2⟩,g⟩,kl⟩,ku⟩,wl⟩,wu⟩,pl⟩,m⟩ := hp
  obtain ⟨l,r⟩ := Finset.mem_Ico.mp hi
  have pi : 0 < i := by omega
  have dl : 0 < den (i+1) i := Nat.le_of_ble_eq_true d1
  have du : 0 < den i (i+1) := Nat.le_of_ble_eq_true d2
  have pe := (node_pos pi).trans_le he.1
  have pt : 0 < T := by linarith [ht.1]
  have pd := den_point pi he du
  have rn : 0 ≤ raw c u E := raw_nn (by linarith [hc.1]) pe pd
  have bd := kernel_sq_bounds pi dl du hc hm he g
  have wh := weight_sq_bounds r ht he
  refine ⟨pd,⟨?_, (mul_le_of_le_one_left rn (gate.range E).2).trans
    (le_out ku (k_hi_pos pi du) bd.2)⟩,?_,
    out_le wl (w_lo_pos i) (by unfold gammaWeight; positivity) wh.1,
    le_out wu (w_hi_pos i) wh.2⟩
  · unfold rate
    rcases pl with hz | ⟨a,b⟩
    · have e : p.l = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_ble_eq_true hz)
      rw [e,out_eq,Nat.cast_zero,zero_div]
      exact mul_nonneg (gate.range E).1 rn
    · have low : node 144 ≤ node i := node_mono (Nat.le_of_ble_eq_true a)
      have top : node (i+1) ≤ node 1296 := node_mono (Nat.succ_le_succ (Nat.le_of_ble_eq_true b))
      have mem : E ∈ Icc (9:ℝ) 81 := by
        convert (show E ∈ Icc (node 144) (node 1296) from
          ⟨low.trans he.1, he.2.trans top⟩) using 2 <;> norm_num [node]
      rw [gate.plateau E mem, one_mul]
      exact out_le kl (k_lo_pos dl) rn bd.1
  · have e : (p.u:ℝ) ≤ 169000000000 := by exact_mod_cast Nat.le_of_ble_eq_true m
    rw [out_eq]
    linarith

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Bosch
