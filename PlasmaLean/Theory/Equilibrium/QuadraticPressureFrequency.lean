/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic
public meta import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational

/-! # Quadratic frequency selection on the outer marked sheet

The rotation is measured in turns per full longitudinal circuit. The
components of its flow vector use radian angles per unit field-line time.
The pressure-chart coverage and continued-fraction approximation estimate
are separate geometric and arithmetic inputs to the corresponding bridges.
-/

public section
noncomputable section

namespace PlasmaLean.Equilibrium.QuadraticPressureFrequency

/-- The original outer marked rotation in turns. -/
def mark : ℝ := Real.sqrt 2 / 2

/-- Projective coordinate centered at the outer mark. -/
def projective (x : ℝ) : ℝ := (x - mark) / (x + mark)

/-- The positive Pell period. -/
def period : ℝ := 17 + 12 * Real.sqrt 2

/-- The action of adding two periodic continued-fraction digits. -/
def pell (x : ℝ) : ℝ := (3 * x + 2) / (4 * x + 3)

/-- Attach any number of Pell periods to a given positive seed. -/
def orbit (seed : ℝ) : ℕ → ℝ
  | 0 => seed
  | n + 1 => pell (orbit seed n)

/-- Exact size bounds for the period of the projective action. -/
theorem period_bounds : 1 < period ∧ period < 34 := by
  have hs := Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
  have hp := Real.sqrt_nonneg (2 : ℝ)
  unfold period
  constructor <;> nlinarith

/-- Cross-ratio linearization of the integer Möbius map. -/
theorem projective_pell {x : ℝ} (hx : 0 ≤ x) :
    projective (pell x) = projective x / period := by
  have hs := Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
  have hp : 0 < Real.sqrt 2 := by positivity
  unfold projective pell mark period
  field_simp
  ring_nf
  simp only [show Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 by rw [pow_succ, hs], hs]
  ring

/-- Every period scales the projective coordinate by the same factor. -/
theorem projective_orbit {seed : ℝ} (hseed : 0 ≤ seed) (n : ℕ) :
    0 ≤ orbit seed n ∧ projective (orbit seed n) = projective seed / period ^ n := by
  induction n with
  | zero => simpa [orbit] using hseed
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · change 0 ≤ (3 * orbit seed n + 2) / (4 * orbit seed n + 3)
      have := ih.1
      positivity
    · rw [orbit, projective_pell ih.1, ih.2, pow_succ]
      ring

/-- A golden-tail seed with prefix [0;1,2]. Its Pell orbit consists of
the even prefixes of the outer rotation with that tail. -/
def goldenSeed : ℝ :=
  let t := (1 + Real.sqrt 5) / 2
  (2 * t + 1) / (3 * t + 1)

/-- The explicit seed lies on the positive-pressure side of the mark. -/
theorem goldenSeed_positive : 0 < goldenSeed ∧ 0 < projective goldenSeed := by
  have hr : 0 < Real.sqrt 2 := by positivity
  have hs := Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
  have ht := Real.sq_sqrt (by norm_num : 0 ≤ (5 : ℝ))
  let t := (1 + Real.sqrt 5) / 2
  have ht0 : 0 < t := by dsimp [t]; positivity
  have ht2 : t < 2 := by dsimp [t]; nlinarith
  have hm : mark < 71 / 100 := by unfold mark; nlinarith
  have hden : 0 < 3 * t + 1 := by positivity
  have hgold : 0 < goldenSeed := by unfold goldenSeed; positivity
  refine ⟨hgold, div_pos (sub_pos.mpr ?_) (add_pos hgold (by unfold mark; positivity))⟩
  change mark < (2 * t + 1) / (3 * t + 1)
  apply (lt_div_iff₀ hden).mpr
  linarith [mul_lt_mul_of_pos_right hm hden]

/-- At every sufficiently small pressure scale P=Ne a member of the
explicit golden-tail orbit lies in the wide projective pressure window. -/
theorem golden_pressure_hit {P : ℝ} (hP : 0 < P) (hsmall : 280 * P ≤ projective goldenSeed) :
    ∃ n : ℕ, 8 * P < projective (orbit goldenSeed n) ∧
      projective (orbit goldenSeed n) < 280 * P := by
  let Y := projective goldenSeed
  have hY : 0 < Y := goldenSeed_positive.2
  obtain ⟨hL, h34⟩ := period_bounds
  have hp : 0 < period := by linarith
  have hfactor : 8 * P / Y < 280 * P / Y * period⁻¹ := by
    rw [← div_eq_mul_inv, lt_div_iff₀ hp, div_mul_eq_mul_div,
      div_lt_div_iff_of_pos_right hY]
    nlinarith [mul_lt_mul_of_pos_right h34 hP]
  obtain ⟨n, h1, h2⟩ := exists_pow_btwn_of_lt_mul hfactor
    (show 0 < 280 * P / Y by positivity) ((div_le_one hY).mpr hsmall)
    (inv_pos.mpr hp) ((inv_lt_one₀ hp).mpr hL)
  refine ⟨n, ?_, ?_⟩ <;> rw [(projective_orbit goldenSeed_positive.1.le n).2]
  · rw [inv_pow] at h1
    simpa [Y, div_eq_mul_inv, mul_comm] using (div_lt_iff₀ hY).mp h1
  · rw [inv_pow] at h2
    simpa [Y, div_eq_mul_inv, mul_comm] using (lt_div_iff₀ hY).mp h2

/-- On one multiplicative period, the six independently enclosed menu
coefficients cover every point from below with factor 19/10. -/
theorem six_cover_cell {a b c d e f L x : ℝ}
    (ha : 1158 ≤ 1000 * a ∧ 1000 * a ≤ 1159)
    (hb : 2189 ≤ 1000 * b ∧ 1000 * b ≤ 2190)
    (hc : 4057 ≤ 1000 * c ∧ 1000 * c ≤ 4058)
    (hd : 7619 ≤ 1000 * d ∧ 1000 * d ≤ 7620)
    (he : 13308 ≤ 1000 * e ∧ 1000 * e ≤ 13309)
    (hf : 24948 ≤ 1000 * f ∧ 1000 * f ≤ 24949)
    (hL : L ≤ 34) (hx : a ≤ x ∧ x ≤ L * a) :
    ∃ y ∈ [a, b, c, d, e, f], y ≤ x ∧ x < 19 / 10 * y := by
  have ha0 : 0 ≤ a := by linarith [ha.1]
  have hw := mul_le_mul_of_nonneg_right hL ha0
  by_cases h1 : x < b
  · exact ⟨a, by simp, hx.1, by linarith [ha.1, hb.2]⟩
  by_cases h2 : x < c
  · exact ⟨b, by simp, by linarith, by linarith [hb.1, hc.2]⟩
  by_cases h3 : x < d
  · exact ⟨c, by simp, by linarith, by linarith [hc.1, hd.2]⟩
  by_cases h4 : x < e
  · exact ⟨d, by simp, by linarith, by linarith [hd.1, he.2]⟩
  by_cases h5 : x < f
  · exact ⟨e, by simp, by linarith, by linarith [he.1, hf.2]⟩
  exact ⟨f, by simp, by linarith, by linarith [hx.2, ha.2, hf.1]⟩

/-- Convert a covering on one period to a projective frequency in the
narrow pressure window, at an exponent large enough to admit every word. -/
theorem narrow_pressure_hit {L a P : ℝ} (menu : List ℝ) (hL : 1 < L) (ha : 0 < a)
    (hP : 0 < P) (hsmall : (31 * P / 2) * L ^ 4 ≤ a)
    (hcover : ∀ x, a ≤ x → x ≤ L * a → ∃ y ∈ menu, y ≤ x ∧ x < 19 / 10 * y) :
    ∃ (n : ℕ) (y : ℝ), 4 ≤ n ∧ y ∈ menu ∧ 8 * P < y / L ^ n ∧ y / L ^ n ≤ 31 * P / 2 := by
  let U := 31 * P / 2
  have hU : 0 < U := by dsimp [U]; positivity
  have hp : 0 < L := by linarith
  have hd : 0 < U * L ^ 4 := by positivity
  have h1 : 1 ≤ L * a / (U * L ^ 4) := (one_le_div hd).mpr
    (hsmall.trans (by nlinarith [mul_le_mul_of_nonneg_right hL.le ha.le]))
  obtain ⟨m, hm, hm'⟩ := exists_nat_pow_near h1 hL
  have hupper := (le_div_iff₀ hd).mp hm
  have hlower := (div_lt_iff₀ hd).mp hm'
  rw [pow_succ] at hlower
  have hleft : a < U * L ^ (4 + m) := by
    apply (mul_lt_mul_iff_right₀ hp).mp
    rw [pow_add]
    linarith only [hlower]
  have hright : U * L ^ (4 + m) ≤ L * a := by rw [pow_add]; linarith only [hupper]
  obtain ⟨y, hmem, hy, hy'⟩ := hcover _ hleft.le hright
  refine ⟨4 + m, y, by omega, hmem, (lt_div_iff₀ (pow_pos hp _)).mpr ?_,
    (div_le_iff₀ (pow_pos hp _)).mpr hy⟩
  dsimp [U] at hy'
  nlinarith [mul_pos hP (pow_pos hp (4 + m))]

/-- Rescaled projective coefficient of the tail [a;b,c,z]. Its numerator
and denominator before applying the projective map are u and v. The sign
records prefix parity and p=4vᵢ−2sᵢ restores the chosen period. -/
def wordValue (T z a b c sign : ℝ) (p : ℕ) : ℝ :=
  let u := (a * b * c + a + c) * z + (a * b + 1)
  let v := (b * c + 1) * z + b
  T ^ (p + 1) * sign * (T * v - u) / (T * u + v)

/-- The six coefficients used on the narrow sheet-current interval. -/
def wordMenu (T z : ℝ) : List ℝ :=
  [wordValue T z 3 8 1 (-1) 2, wordValue T z 4 8 1 (-1) 2,
   wordValue T z 8 1 8 (-1) 2, wordValue T z 1 1 8 1 4,
   wordValue T z 2 2 2 (-1) 10, wordValue T z 2 1 4 (-1) 6]

private theorem word_bounds {T z : ℝ} (hT : T ∈ Set.Icc 2.414213562373 2.414213562374)
    (hz : z ∈ Set.Icc 1.618033988749 1.618033988750) :
    (1000 * wordValue T z 3 8 1 (-1) 2 ∈ Set.Icc 1158 1159) ∧
    (1000 * wordValue T z 4 8 1 (-1) 2 ∈ Set.Icc 2189 2190) ∧
    (1000 * wordValue T z 8 1 8 (-1) 2 ∈ Set.Icc 4057 4058) ∧
    (1000 * wordValue T z 1 1 8 1 4 ∈ Set.Icc 7619 7620) ∧
    (1000 * wordValue T z 2 2 2 (-1) 10 ∈ Set.Icc 13308 13309) ∧
    (1000 * wordValue T z 2 1 4 (-1) 6 ∈ Set.Icc 24948 24949) := by
  have hT0 : 0 < T := lt_of_lt_of_le (by norm_num) hT.1
  have hz0 : 0 < z := lt_of_lt_of_le (by norm_num) hz.1
  simp only [wordValue, ← mul_div_assoc, Set.mem_Icc]
  repeat' constructor
  all_goals
    first | apply (le_div_iff₀ (by positivity)).mpr | apply (div_le_iff₀ (by positivity)).mpr
    dyadic_interval [prec := 48]

/-- The actual six quadratic words hit the pressure interval at every
sufficiently small P=Ne. Only the explicit smallness inequality is needed
for this arithmetic statement. -/
theorem quadratic_menu_pressure_hit {P : ℝ} (hP : 0 < P)
    (hsmall : (31 * P / 2) * period ^ 4 ≤
      wordValue (1 + Real.sqrt 2) ((1 + Real.sqrt 5) / 2) 3 8 1 (-1) 2) :
    ∃ (n : ℕ) (y : ℝ), 4 ≤ n ∧ y ∈ wordMenu (1 + Real.sqrt 2) ((1 + Real.sqrt 5) / 2) ∧
      8 * P < y / period ^ n ∧ y / period ^ n ≤ 31 * P / 2 := by
  have hs := Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))
  have hz := Real.sq_sqrt (by norm_num : 0 ≤ (5:ℝ))
  have hT : 1 + Real.sqrt 2 ∈ Set.Icc 2.414213562373 2.414213562374 := by
    constructor <;> nlinarith [Real.sqrt_nonneg (2:ℝ)]
  have ht : (1 + Real.sqrt 5) / 2 ∈ Set.Icc 1.618033988749 1.618033988750 := by
    constructor <;> nlinarith [Real.sqrt_nonneg (5:ℝ)]
  obtain ⟨a, b, c, d, e, f⟩ := word_bounds hT ht
  apply narrow_pressure_hit _ period_bounds.1 (by linarith [a.1]) hP hsmall
  exact fun x h1 h2 => six_cover_cell a b c d e f period_bounds.2.le ⟨h1, h2⟩

/-- On a physical action chart with the specified endpoint and twist
bounds, the selected exact quadratic projective value is realized by a
unique interior current. Y is the exterior projective rotation at the
fixed pressure e; N is the complete device's turn count. -/
theorem selected_sheet_current {N e : ℝ} (hN : 0 < N) (he : 0 < e) (Y : ℝ → ℝ)
    (hcont : ContinuousOn Y (Set.Icc (3 * e) (6 * e)))
    (htwist : StrictMonoOn Y (Set.Icc (3 * e) (6 * e)))
    (hleft : Y (3 * e) < 8 * (N * e)) (hright : 31 * (N * e) / 2 < Y (6 * e))
    (hsmall : (31 * (N * e) / 2) * period ^ 4 ≤
      wordValue (1 + Real.sqrt 2) ((1 + Real.sqrt 5) / 2) 3 8 1 (-1) 2) :
    ∃ (n : ℕ) (y : ℝ), 4 ≤ n ∧ y ∈ wordMenu (1 + Real.sqrt 2) ((1 + Real.sqrt 5) / 2) ∧
      ∃! j : ℝ, j ∈ Set.Ioo (3 * e) (6 * e) ∧ Y j = y / period ^ n := by
  obtain ⟨n, y, hn, hy, hl, hu⟩ := quadratic_menu_pressure_hit (mul_pos hN he) hsmall
  have hlow := hleft.trans hl
  have hupp := hu.trans_lt hright
  obtain ⟨j, hj, hY⟩ := intermediate_value_Icc (by linarith : 3 * e ≤ 6 * e) hcont
    (show y / period ^ n ∈ Set.Icc _ _ from ⟨hlow.le, hupp.le⟩)
  have hlowj : 3 * e < j := hj.1.lt_of_ne fun h => (hlow.ne (h ▸ hY))
  have huppj : j < 6 * e := hj.2.lt_of_ne fun h => hupp.ne (hY ▸ congrArg Y h)
  refine ⟨n, y, hn, hy, j,⟨⟨hlowj, huppj⟩, hY⟩,?_⟩
  exact fun j' h' => htwist.injOn ⟨h'.1.1.le, h'.1.2.le⟩ hj (h'.2.trans hY.symm)

/-- A bounded-type rational approximation inequality for the slope,
and the longitude clock lower bound, control the full two-index vector.
Use D=10 for maximal digit 8, D=4 for maximal digit 2. -/
theorem full_clock_divisor {r ω D N : ℝ} (hD : 1 ≤ D) (hN : 0 < N)
    (hclock : 1 / (2 * N) ≤ ω)
    (happrox : ∀ (m n : ℤ), m ≠ 0 → 1 / (D * |(m : ℝ)|) ≤ |(m : ℝ) * r + (n : ℝ)|)
    (m n : ℤ) (hk : m ≠ 0 ∨ n ≠ 0) :
    1 / (2 * N * D * Real.sqrt ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) ≤
      |(m : ℝ) * (ω * r) + (n : ℝ) * ω| := by
  let W := Real.sqrt ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)
  have hmW : |(m : ℝ)| ≤ W := Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith [sq_nonneg (n : ℝ)])
  have hnW : |(n : ℝ)| ≤ W := Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith [sq_nonneg (m : ℝ)])
  have hω : 0 < ω := (by positivity : 0 < 1 / (2 * N)).trans_le hclock
  have hD0 : 0 < D := by linarith
  change 1 / (2 * N * D * W) ≤ _
  rw [show (m : ℝ) * (ω * r) + (n : ℝ) * ω = ω * ((m : ℝ) * r + (n : ℝ)) by ring,
    abs_mul, abs_of_pos hω]
  by_cases hm : m = 0
  · have hn : n ≠ 0 := hk.resolve_left (by simpa using hm)
    have hn1 : 1 ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have hW1 := hn1.trans hnW
    simp only [hm, Int.cast_zero, zero_mul, zero_add]
    calc
      _ ≤ 1 / (2 * N) := by
        apply one_div_le_one_div_of_le (by positivity)
        calc
          2 * N = 2 * N * 1 * 1 := by ring
          _ ≤ _ := by gcongr
      _ ≤ ω * |(n : ℝ)| := by simpa using mul_le_mul hclock hn1 (by norm_num : (0:ℝ) ≤ 1) hω.le
  · have hm0 : 0 < |(m : ℝ)| := abs_pos.mpr (by exact_mod_cast hm)
    calc
      _ ≤ 1 / (2 * N * D * |(m : ℝ)|) := by
        apply one_div_le_one_div_of_le (by positivity)
        gcongr
      _ = (1 / (2 * N)) * (1 / (D * |(m : ℝ)|)) := by ring
      _ ≤ _ := mul_le_mul hclock (happrox m n hm) (by positivity) hω.le

end PlasmaLean.Equilibrium.QuadraticPressureFrequency
