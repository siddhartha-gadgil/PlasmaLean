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

/-! # Scalar closure of the charge and electric work bounds -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Reaction

open Filter Real Asymptotics
open scoped Topology

/-- Explicit coefficient for the spacetime charge norm. -/
def chargeFactor (C : ℝ) : ℝ := max (4*C) ((2*C)^3)

/-- Explicit coefficient for the electric work. -/
def workFactor (C : ℝ) : ℝ := C * chargeFactor C ^ (9/10 : ℝ)

/-- Balance the radius-dependent contributions and absorb the fractional power
of the charge norm. The constants do not depend on the scale. -/
theorem work_power {A Y R C W : ℝ} (ha : 1 ≤ A) (hy : 0 ≤ Y) (hc : 0 < C)
    (hr : R = A ^ (7/20 : ℝ))
    (b : Y ≤ C * ((A*R) ^ (1/2 : ℝ) + A ^ (2/3 : ℝ) * R ^ (-1/6 : ℝ) +
      A ^ (5/9 : ℝ) * R ^ (-17/18 : ℝ) * Y ^ (2/3 : ℝ)))
    (w : W ≤ C * A ^ (17/20 : ℝ) * Y ^ (9/10 : ℝ)) :
    Y ≤ chargeFactor C * A ^ (27/40 : ℝ) ∧ W ≤ workFactor C * A ^ (583/400 : ℝ) := by
  subst R
  have pa : 0 < A := by linarith
  have a : (A * A ^ (7/20 : ℝ)) ^ (1/2 : ℝ) = A ^ (27/40 : ℝ) := by
    rw [Real.mul_rpow pa.le (by positivity), ← Real.rpow_mul pa.le, ← Real.rpow_add pa]
    norm_num
  have d : A ^ (2/3 : ℝ) * (A ^ (7/20 : ℝ)) ^ (-1/6 : ℝ) ≤ A ^ (27/40 : ℝ) := by
    rw [← Real.rpow_mul pa.le, ← Real.rpow_add pa]
    exact Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
  have e : A ^ (5/9 : ℝ) * (A ^ (7/20 : ℝ)) ^ (-17/18 : ℝ) = A ^ (9/40 : ℝ) := by
    rw [← Real.rpow_mul pa.le, ← Real.rpow_add pa]
    norm_num
  rw [a, e] at b
  have y : Y ≤ chargeFactor C * A ^ (27/40 : ℝ) := by
    by_cases h : Y ≤ 4*C*A ^ (27/40 : ℝ)
    · exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have py : 0 < Y := lt_of_le_of_lt (by positivity) (lt_of_not_ge h)
    have k : Y ≤ 2*C*A ^ (9/40 : ℝ) * Y ^ (2/3 : ℝ) := by
      linarith only [b, h, mul_le_mul_of_nonneg_left d hc.le]
    have k3 := pow_le_pow_left₀ hy k 3
    have eq (x r : ℝ) (px : 0 ≤ x) : (x ^ r)^3 = x ^ (r * 3) := by
      rw [Real.rpow_mul px, Real.rpow_ofNat]
    rw [mul_pow, mul_pow, eq A _ pa.le, eq Y _ hy,
      show (9/40 : ℝ) * 3 = 27/40 by norm_num,
      show (2/3 : ℝ) * 3 = 2 by norm_num, Real.rpow_two] at k3
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right (4*C) ((2*C)^3)) (by positivity))
    apply le_of_mul_le_mul_right _ (show 0 < Y^2 by positivity)
    linarith only [k3]
  have pf : 0 ≤ chargeFactor C := le_trans (by positivity) (le_max_left _ _)
  refine ⟨y, w.trans ?_⟩
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy y (by norm_num : (0:ℝ) ≤ 9/10))
    (by positivity : 0 ≤ C * A ^ (17/20 : ℝ))).trans_eq ?_
  rw [Real.mul_rpow pf (by positivity), ← Real.rpow_mul pa.le, workFactor,
    show (583/400 : ℝ) = 17/20 + 27/40 * (9/10) by norm_num, Real.rpow_add pa]
  ring

/-- The exact condition for the work exponent to lie below volume growth. -/
theorem work_threshold (p : ℝ) :
    (2 + 9*p/5)*(583/400) < 3 ↔ p < 170/5247 := by constructor <;> intro h <;> linarith

/-- The logarithmic factor is absorbed by the strict gap in the power.
Here the duration is τ times the size to the power p. -/
theorem work_subvolume {p τ : ℝ} (hp : p < 170/5247) (pt : 0 ≤ τ) (K : ℝ) :
    (fun L : ℝ => K * (L^2 * (Real.log L)^2 * (τ * L^p) ^ (9/5 : ℝ)) ^ (583/400 : ℝ))
      =o[atTop] fun L => L^3 := by
  let b := (2 + 9*p/5)*(583/400)
  have gap : 0 < 3 - b := sub_pos.mpr ((work_threshold p).mpr hp)
  have h := ((isLittleO_log_rpow_rpow_atTop (2*(583/400)) gap).mul_isBigO
    (isBigO_refl (fun L : ℝ => L^b) atTop)).const_mul_left (K * τ ^ ((9/5 : ℝ)*(583/400)))
  refine h.congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with L hL
    have pl : 0 < L := by linarith
    have lg := Real.log_pos hL
    have eq : L^b = L ^ ((2:ℝ)*(583/400)) * L ^ (p * (9/5) * (583/400)) := by
      rw [← Real.rpow_add pl]
      congr 1
      unfold b
      ring
    rw [eq, Real.mul_rpow (show 0 ≤ L^2 * (Real.log L)^2 by positivity) (by positivity),
      Real.mul_rpow (sq_nonneg L) (sq_nonneg (Real.log L)),
      Real.mul_rpow pt (show 0 ≤ L^p by positivity),
      Real.mul_rpow (show 0 ≤ τ ^ (9/5 : ℝ) by positivity) (by positivity),
      ← Real.rpow_mul pt, ← Real.rpow_mul pl.le p, ← Real.rpow_mul pl.le,
      ← Real.rpow_two L, ← Real.rpow_two (Real.log L), ← Real.rpow_mul pl.le,
      ← Real.rpow_mul lg.le]
    ring
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    rw [← Real.rpow_add hL, sub_add_cancel, Real.rpow_ofNat]

/-- A nonnegative work quantity bounded by the preceding estimate is itself
negligible per unit volume. -/
theorem work_negligible {p τ K : ℝ} {W : ℝ → ℝ}
    (hp : p < 170/5247) (pt : 0 ≤ τ)
    (hw : ∀ᶠ L in atTop, 0 ≤ W L ∧
      W L ≤ K * (L^2 * (Real.log L)^2 * (τ * L^p) ^ (9/5 : ℝ)) ^ (583/400 : ℝ)) :
    W =o[atTop] fun L => L^3 := by
  refine IsBigO.trans_isLittleO ?_ (work_subvolume hp pt K)
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [hw] with L h
  rw [Real.norm_eq_abs, abs_of_nonneg h.1, one_mul, Real.norm_eq_abs]
  exact h.2.trans (le_abs_self _)

end PlasmaLean.Circular.Construction.Flow.Persist.Reaction
