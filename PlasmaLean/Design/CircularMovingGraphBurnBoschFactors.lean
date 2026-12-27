/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnBoschWeights

/-! # The accepted Bosch–Hale law and its polynomial factors -/

@[expose] public section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Bosch
open Real Set


/-- The coefficient varies from 52000 to 52002. -/
noncomputable def numerator (c E : ℝ) :=
  69270 + 745400000*E + 2050000*E^2 + c*E^3

/-- Keep the argument of the negative quadratic term separate. -/
noncomputable def denominator (E F : ℝ) :=
  1 + 63.8*E + 0.00006981*E^3 + 0.0001728*E^4 - 0.995*F^2

noncomputable def gamow (E : ℝ) := 34.3827 / √E

/-- u is the reduced mass in 10⁻³⁰ kg. The speed is in m/s and E in keV. -/
noncomputable def speed (u E : ℝ) := √(320435326800000 * E / u)

/-- Unwindowed kernel in 10⁻²² m³/s, used only for 8 ≤ E ≤ 90. -/
noncomputable def raw (c u E : ℝ) :=
  numerator c E * exp (-gamow E) * speed u E / (10^9*E*denominator E E)

/-- Numerator scaled by 16³. -/
def nom (c i : ℕ) :=
  69270*16^3 + 745400000*i*16^2 + 2050000*i^2*16 + c*i^3

/-- Denominator scaled by 10⁸ · 16⁴. -/
def den (i j : ℕ) :=
  10^8*16^4 + 6380000000*i*16^3 + 6981*i^3*16 + 17280*i^4 - 99500000*j^2*16^2

lemma nom_val (c i : ℕ) :
    (nom c i:ℝ) = 16^3*numerator c (node i) := by
  unfold nom numerator node
  push_cast
  ring

lemma den_val {i j : ℕ} (h : 0 < den i j) :
    (den i j:ℝ) = 10^8*16^4*denominator (node i) (node j) := by
  unfold den at h ⊢
  rw [Nat.cast_sub (Nat.sub_pos_iff_lt.mp h).le]
  unfold denominator node
  push_cast
  ring

lemma den_pos {i j : ℕ} (h : 0 < den i j) :
    0 < denominator (node i) (node j) := by
  have z : (0:ℝ) < den i j := by exact_mod_cast h
  rw [den_val h] at z
  linarith

lemma nom_mono {c c' E E' : ℝ} (hc : 0 ≤ c) (hc' : c ≤ c') (he : 0 ≤ E)
    (he' : E ≤ E') : numerator c E ≤ numerator c' E' := by
  have := hc.trans hc'
  have := he.trans he'
  unfold numerator
  gcongr

lemma den_mono {E E' F F' : ℝ} (he : 0 ≤ E) (he' : E ≤ E')
    (hf : 0 ≤ F') (hf' : F' ≤ F) : denominator E F ≤ denominator E' F' := by
  unfold denominator
  gcongr

lemma node_mono : Monotone node := by
  intro i j hij
  unfold node
  gcongr

lemma node_pos {i : ℕ} (h : 0 < i) : 0 < node i := by unfold node; positivity

noncomputable def prefK (c u x y : ℝ) :=
  (numerator c x / (10^9*y*denominator y x))^2 * (320435326800000*x/u)

/-- Squaring removes the physical square root. The two indices represent
opposite panel endpoints. -/
def baseK (c u i j : ℕ) : Ratio :=
  ⟨(nom c i*10^8*16^2)^2*(320435326800000*i),
    (10^9*j*den j i)^2*(16*u)⟩

lemma baseK_val {i j : ℕ} (c u : ℕ) (h : 0 < den j i) :
    (baseK c u i j).value = prefK c u (node i) (node j) := by
  simp only [Ratio.value, baseK, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    nom_val, den_val h]
  unfold prefK node
  ring

lemma prefK_mono {c c' u u' x x' y y' : ℝ}
    (hc : 0 ≤ c) (hc' : c ≤ c') (hu : 0 < u) (hu' : u ≤ u')
    (hx : 0 < x) (hx' : x ≤ x') (hy : 0 < y) (hy' : y ≤ y')
    (hd : 0 < denominator y x') : prefK c u' x y' ≤ prefK c' u x' y := by
  have e := den_mono hy.le hy' hx.le hx'
  have d := hd.trans_le e
  have pos := hx.trans_le hx'
  have pos' := hy.trans_le hy'
  have nc : 0 ≤ numerator c x := by unfold numerator; positivity
  have n := nom_mono hc hc' hx.le hx'
  have := nc.trans n
  have u'pos := hu.trans_le hu'
  unfold prefK
  gcongr

lemma raw_square {u E : ℝ} (c : ℝ) (hu : 0 < u) (he : 0 ≤ E) :
    raw c u E ^ 2 = prefK c u E E * exp (-gamow E)^2 := by
  rw [raw, div_pow, mul_pow, mul_pow, speed, Real.sq_sqrt (by positivity)]
  unfold prefK
  ring

lemma raw_nn {c u E : ℝ} (hc : 0 ≤ c) (he : 0 < E)
    (hd : 0 < denominator E E) : 0 ≤ raw c u E := by
  unfold raw numerator speed
  positivity

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Bosch
