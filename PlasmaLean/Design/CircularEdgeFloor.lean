/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSteadyHeat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

/-! # Necessary field strength and escape fraction in the thin edge model -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Heat
open Fusion DTPlasma

variable {V W S X M a χ P F Z : ℝ}

theorem proton_floor {v m e : ℝ} (pv : 0 < v)
    (energy : m*v^2 = 2*0.1*keV) (ml : 1.67e-27 ≤ m)
    (mu : m ≤ 1.68e-27) (pe : 0 < e) (eh : e ≤ 1.61e-19) :
    0.25 ≤ v*(m*v/e)^2 := by
  unfold keV at energy
  have speed : 137000 ≤ v := by
    by_contra! h
    have sm := pow_lt_pow_left₀ h pv.le (by norm_num : (2:ℕ) ≠ 0)
    linarith only [energy,mul_le_mul_of_nonneg_right mu (sq_nonneg v),sm]
  have b : 0.0014 ≤ m*v/e := by
    rw [le_div_iff₀ pe]
    linarith only [eh,mul_le_mul ml speed (by norm_num) (by linarith)]
  linarith only [mul_le_mul speed (pow_le_pow_left₀ (by norm_num) b 2)
    (by norm_num) pv.le]

theorem edge_floor (pv : 0 < V) (pw : 0 < W) (small : W ≤ 1e-5*V)
    (area : 4*V ≤ S) (metric : 1/8 ≤ M) (px : 0 < X) (pa : 0 < a) (ah : a ≤ 0.25)
    (gyro : 0.25/(X^2*a) ≤ χ)
    (heat : 3*1e22*keV*0.1*S^2*M*χ/W ≤ P) :
    9.6e10*V/X^2 ≤ P := by
  have ps := (show 0 < 4*V by positivity).trans_le area
  have pm := (by norm_num : (0:ℝ) < 1/8).trans_le metric
  have chi : 1/X^2 ≤ χ := by
    apply le_trans _ gyro
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left ah (sq_nonneg X)]
  apply le_trans _ heat
  rw [le_div_iff₀ pw]
  unfold keV
  calc
    _ ≤ 9.6e10*V/X^2*(1e-5*V) := mul_le_mul_of_nonneg_left small (by positivity)
    _ ≤ 3*1e22*1.602176634e-16*0.1*(4*V)^2*(1/8)*(1/X^2) := by
      field_simp
      nlinarith
    _ ≤ _ := by gcongr

theorem emission_floor {σ c T μ : ℝ} (pv : 0 < V) (px : 0 < X)
    (hs : 6.65e-29 ≤ σ) (hc : 2.99e8 ≤ c)
    (pt : 0 < T) (ht : T ≤ 512) (pm : 0 < μ) (hm : μ ≤ 1.26e-6)
    (b : X^2/16 ≤ M) :
    3500*X^2*V ≤ 4*σ*c*1e20*10*M*V/(T*(2*μ)) := by
  have ps := (by norm_num : (0:ℝ) < 6.65e-29).trans_le hs
  have pmM : 0 < M := lt_of_lt_of_le (by positivity) b
  have pc := (by norm_num : (0:ℝ) < 2.99e8).trans_le hc
  calc
    _ ≤ 4*6.65e-29*2.99e8*1e20*10*(X^2/16)*V/(512*(2*1.26e-6)) := by
      rw [le_div_iff₀ (by norm_num)]
      linarith only [show 0 < X^2*V by positivity]
    _ ≤ _ := by gcongr


/-- Necessary conditions under an extra net radiative loss Z. X is the minimum
field on the plasma side of the outer face, in tesla. F is an escape fraction. -/
theorem radiation_test {sv : ℝ → ℝ} {A B : ℝ}
    (pv : 0 < V) (pw : 0 < W) (small : W ≤ 1e-5*V)
    (lo : 1.124e-22 ≤ sv 10) (hi : sv 10 ≤ 1.148e-22)
    (px : 0 < X) (pf : 0 ≤ F) (floor : 9.6e10*V/X^2 ≤ P)
    (extra : F*(3500*X^2*V) ≤ Z)
    (aux : A+B ≤ 0.2*(core V).bremsPower 10)
    (balance : 0.9*(core V).alphaPower sv 10 + A+B =
      (core V).bremsPower 10+(edge W).bremsPower 0.1+P+Z) :
    8000 < X ∧ F < 1.3e-9 := by
  obtain ⟨_,r,_,h,_⟩ := power_margins pv lo hi
  have e := (radiation pw small).1
  have budget : P+Z < 1309*V := by linarith only [r,h,e,aux,balance]
  have low : 9.6e10*V ≤ P*X^2 := (div_le_iff₀ (by positivity)).mp floor
  constructor
  · have p : P < 1309*V := by
      have nz : 0 ≤ Z := le_trans (by positivity) extra
      linarith
    have l := low.trans_lt (mul_lt_mul_of_pos_right p (sq_pos_of_pos px))
    by_contra! bad
    linarith only [l,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ px.le bad 2) pv.le,pv]
  · by_contra! bad
    have b := mul_lt_mul_of_pos_right budget (sq_pos_of_pos px)
    have u := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right bad (by positivity)).trans extra) (sq_nonneg X)
    have q := mul_nonneg pv.le (sq_nonneg (2*9.6e10-1309*X^2))
    linarith only [b,u,q,low,show 0 < V*(X^2)^2 by positivity]

end PlasmaLean.Circular.Heat
