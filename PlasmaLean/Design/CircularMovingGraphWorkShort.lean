/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Short interval work estimates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Reaction

open Filter Real Asymptotics
open scoped Topology

private theorem scale_term {M A k : ℝ} (pm : 0 < M) (pa : 0 < A)
    (pk : 1/2 ≤ k) (uk : k ≤ 1) (m a h r : ℝ)
    (ph : -1 ≤ h)
    (bm : m + (-5/7)*h + (1/7)*r ≤ 4/7)
    (ba : a + (-3/7)*h + (2/7)*r ≤ 9/14)
    (hm : 1 ≤ M) (ha : 1 ≤ A) :
    M^m * (k * (M^(-5/7:ℝ) * A^(-3/7:ℝ)))^h * A^a *
      (M^(1/7:ℝ)*A^(2/7:ℝ))^r ≤ 2 * (M^(4/7:ℝ) * A^(9/14:ℝ)) := by
  have kp : 0 < k := by linarith
  have kh : k^h ≤ 2 := by
    refine (Real.rpow_le_rpow_of_exponent_ge kp uk ph).trans ?_
    rw [Real.rpow_neg_one, inv_le_iff_one_le_mul₀ kp]
    linarith
  have mm := Real.rpow_le_rpow_of_exponent_le hm bm
  have aa := Real.rpow_le_rpow_of_exponent_le ha ba
  refine le_trans ?_ (mul_le_mul kh (mul_le_mul mm aa (by positivity) (by positivity))
    (by positivity) (by norm_num))
  rw [Real.mul_rpow kp.le (by positivity), Real.mul_rpow (by positivity : 0 ≤ M^(-5/7:ℝ))
    (by positivity), Real.mul_rpow (by positivity : 0 ≤ M^(1/7:ℝ)) (by positivity)]
  simp only [← Real.rpow_mul pm.le, ← Real.rpow_mul pa.le, Real.rpow_add pm, Real.rpow_add pa]
  exact le_of_eq (by ring)

/-- On any interval between half and all the nominal length, bound the RMS
charge by the balanced scale. The fourth coefficient is M to the power 4/3. -/
theorem short_charge {M A h R C Y k : ℝ} (hm : 1 ≤ M) (ha : 1 ≤ A) (pc : 0 ≤ C)
    (pk : 1/2 ≤ k) (uk : k ≤ 1)
    (hh : h = k * (M^(-5/7:ℝ) * A^(-3/7:ℝ))) (hr : R = M^(1/7:ℝ)*A^(2/7:ℝ))
    (b : Y / Real.sqrt h ≤ C * ((M*A*R)^(1/2:ℝ) +
      M^(1/3:ℝ) * h^(-1/2:ℝ) * A^(2/3:ℝ) * R^(-5/6:ℝ) +
      M^(1/3:ℝ) * h^(1/6:ℝ) * A^(2/3:ℝ) * R^(-1/6:ℝ) +
      M^(4/3:ℝ) * h^(1/2:ℝ) * A^(5/3:ℝ) * R^(-17/6:ℝ))) :
    Y / Real.sqrt h ≤ 7*C * (M^(4/7:ℝ) * A^(9/14:ℝ)) := by
  have pm : 0 < M := by linarith
  have pa : 0 < A := by linarith
  have fst : (M*A*R)^(1/2:ℝ) = M^(4/7:ℝ)*A^(9/14:ℝ) := by
    rw [hr, Real.mul_rpow (mul_pos pm pa).le (by positivity), Real.mul_rpow pm.le pa.le,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul pm.le, ← Real.rpow_mul pa.le,
      mul_mul_mul_comm, ← Real.rpow_add pm, ← Real.rpow_add pa]
    norm_num
  rw [fst] at b
  subst h R
  have d := scale_term pm pa pk uk (1/3) (2/3) (-1/2) (-5/6)
    (by norm_num) (by norm_num) (by norm_num) hm ha
  have e := scale_term pm pa pk uk (1/3) (2/3) (1/6) (-1/6)
    (by norm_num) (by norm_num) (by norm_num) hm ha
  have f := scale_term pm pa pk uk (4/3) (5/3) (1/2) (-17/6)
    (by norm_num) (by norm_num) (by norm_num) hm ha
  linarith only [b, mul_le_mul_of_nonneg_left d pc, mul_le_mul_of_nonneg_left e pc,
    mul_le_mul_of_nonneg_left f pc]

/-- Absorb the nonlinear term in G14 before choosing the interval length. -/
theorem short_absorb {M A h R C Z Y : ℝ} (pm : 0 < M) (pa : 0 < A) (ph : 0 < h)
    (pr : 0 < R) (pc : 0 ≤ C) (pz : 0 ≤ Z) (py : 0 ≤ Y)
    (b : Y ≤ C * (Z + M^(4/9:ℝ) * h^(1/6:ℝ) * A^(5/9:ℝ) * R^(-17/18:ℝ) * Y^(2/3:ℝ))) :
    Y ≤ max (2*C) ((2*C)^3) *
      (Z + M^(4/3:ℝ) * h^(1/2:ℝ) * A^(5/3:ℝ) * R^(-17/6:ℝ)) := by
  by_cases l : Y ≤ 2*C*Z
  · exact l.trans (mul_le_mul (le_max_left _ _) (le_add_of_nonneg_right (by positivity))
      pz (le_trans (by positivity) (le_max_left _ _)))
  have yp : 0 < Y := lt_of_le_of_lt (by positivity) (lt_of_not_ge l)
  have k : Y ≤ 2*C*(M^(4/9:ℝ) * h^(1/6:ℝ) * A^(5/9:ℝ) * R^(-17/18:ℝ)) * Y^(2/3:ℝ) := by
    linarith only [b,l]
  have eq (x r : ℝ) (px : 0 ≤ x) : (x ^ r)^3 = x ^ (r * 3) := by
    rw [Real.rpow_mul px, Real.rpow_ofNat]
  have k3 := pow_le_pow_left₀ py k 3
  rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, eq M _ pm.le, eq h _ ph.le,
    eq A _ pa.le, eq R _ pr.le, eq Y _ py] at k3
  norm_num at k3
  refine le_trans ?_ (mul_le_mul (le_max_right (2*C) ((2*C)^3))
    (le_add_of_nonneg_left pz) (by positivity) (le_trans (by positivity) (le_max_left _ _)))
  apply le_of_mul_le_mul_right _ (show 0 < Y^2 by positivity)
  linarith only [k3]

/-- Convert an RMS field estimate into an interval work bound. -/
theorem short_work {M A C D h Y W : ℝ} (pm : 0 < M) (pa : 0 < A)
    (pc : 0 ≤ C) (pd : 0 ≤ D) (ph : 0 ≤ h) (py : 0 ≤ Y)
    (b : Y ≤ C * (M^(4/7:ℝ) * A^(9/14:ℝ)))
    (w : W ≤ D * h * M^(1/5:ℝ) * A^(17/20:ℝ) * Y^(9/10:ℝ)) :
    W ≤ (D * C^(9/10:ℝ)) * h * M^(5/7:ℝ) * A^(10/7:ℝ) := by
  refine w.trans ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow py b (by norm_num : (0:ℝ) ≤ 9/10)) (by positivity)).trans_eq ?_)
  rw [Real.mul_rpow pc (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul pm.le, ← Real.rpow_mul pa.le,
    show (5/7:ℝ) = 1/5 + 4/7*(9/10) by norm_num,
    show (10/7:ℝ) = 17/20 + 9/14*(9/10) by norm_num, Real.rpow_add pm, Real.rpow_add pa]
  ring

/-- The threshold for inverse-cube scattering. -/
theorem short_threshold (p : ℝ) :
    p + (2 + p*(4/5))*(10/7) < 3 ↔ p < 1/15 := by constructor <;> intro h <;> linarith

/-- With the fixed constants absorbed into K, the work bound grows strictly
slower than volume whenever the duration exponent obeys the indicated gap. -/
theorem short_subvolume {p τ κ : ℝ} (hp : p + (2+p*κ)*(10/7) < 3)
    (pt : 0 ≤ τ) (K : ℝ) :
    (fun L : ℝ => K * (τ * L^p) * (L^2 * (Real.log L)^2 * (τ * L^p)^κ)^(10/7:ℝ))
      =o[atTop] fun L => L^3 := by
  let b := p + (2+p*κ)*(10/7)
  have gap : 0 < 3 - b := sub_pos.mpr hp
  have h := ((isLittleO_log_rpow_rpow_atTop (2*(10/7)) gap).mul_isBigO
    (isBigO_refl (fun L : ℝ => L^b) atTop)).const_mul_left (K * τ * τ ^ (κ*(10/7)))
  refine h.congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with L hL
    have pl : 0 < L := by linarith
    have lg := Real.log_pos hL
    have eq : L^b = L^p * (L ^ ((2:ℝ)*(10/7)) * L ^ (p * κ * (10/7))) := by
      rw [← Real.rpow_add pl, ← Real.rpow_add pl]
      congr 1
      unfold b
      ring
    rw [eq, Real.mul_rpow (show 0 ≤ L^2 * (Real.log L)^2 by positivity) (by positivity),
      Real.mul_rpow (sq_nonneg L) (sq_nonneg (Real.log L)),
      Real.mul_rpow pt (show 0 ≤ L^p by positivity),
      Real.mul_rpow (show 0 ≤ τ ^ κ by positivity) (by positivity),
      ← Real.rpow_mul pt, ← Real.rpow_mul pl.le p, ← Real.rpow_mul pl.le,
      ← Real.rpow_two L, ← Real.rpow_two (Real.log L), ← Real.rpow_mul pl.le,
      ← Real.rpow_mul lg.le]
    ring
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    rw [← Real.rpow_add hL, sub_add_cancel, Real.rpow_ofNat]

/-- The partition introduces no loss beyond its total duration. -/
theorem sum_short_work {ι : Type} (I : Finset ι) {w h : ι → ℝ} {S K M A : ℝ}
    (b : ∀ i ∈ I, w i ≤ K * h i * M^(5/7:ℝ) * A^(10/7:ℝ))
    (s : ∑ i ∈ I, h i = S) :
    ∑ i ∈ I, w i ≤ K * S * M^(5/7:ℝ) * A^(10/7:ℝ) := by
  refine (Finset.sum_le_sum b).trans_eq ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, s]

/-- Inverse-cube angular scattering, with fixed mass bound and the constant
in the scale absorbed into K. -/
theorem short_negligible {p τ K M : ℝ} {W : ℝ → ℝ} (hp : p < 1/15) (pt : 0 ≤ τ)
    (hw : ∀ᶠ L in atTop, 0 ≤ W L ∧ W L ≤ K * (τ * L^p) * M^(5/7:ℝ) *
      (L^2 * (Real.log L)^2 * (τ * L^p)^(4/5:ℝ))^(10/7:ℝ)) :
    W =o[atTop] fun L => L^3 := by
  refine IsBigO.trans_isLittleO ?_ (short_subvolume
    ((short_threshold p).mpr hp) pt (K * M^(5/7:ℝ)))
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [hw] with L h
  rw [Real.norm_eq_abs, abs_of_nonneg h.1, one_mul, Real.norm_eq_abs, mul_right_comm K]
  exact h.2.trans (le_abs_self _)

end PlasmaLean.Circular.Construction.Flow.Persist.Reaction
