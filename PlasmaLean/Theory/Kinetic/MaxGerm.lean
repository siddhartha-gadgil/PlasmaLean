/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Kinetic.WellIdentities
public import PlasmaLean.Theory.Kinetic.LogGerm
public import PlasmaLean.Theory.Kinetic.AnalyticAction
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The log-analytic germ of an interior maximum (Q-37(b), claim 36, N-220)

Source: "Proofs for PlasmaLean" (15 December 2026), Q-37(b), "Analytic continuation at
nondegenerate critical heights", p. 19. In a Morse coordinate `x` at an interior maximum of
height `c`, with `b = c − x²` and arclength density `e(x) = g'(x)`, the contribution of the
window `|x| ≤ ρ` to the action at height `c + t` is `√2 · ∫_{−ρ}^{ρ} √(x² + t) e(x) dx` (real
square root, zero where `x² + t < 0`).

* `I_eq`: `Iₙ(t) = Pₙ(t) + qₙ t^{n+1} log |t|`, from `WellIdentities.I0_eq` and
  `WellIdentities.In_recurrence`.
* `Pc`: the holomorphic extension of `Pₙ` to `|z| < ρ²/2`, `Pc_real`, `Pc_differentiableOn`, and
  the bound `Pc_bound`: `‖Pc n z‖ ≤ K ρ^{2n}` on `|z| ≤ ρ²/4`.
* `maxPiece_logGerm`: **if `e` has a power series of radius `> ρ` at `0`, then
  `t ↦ ∫_{−ρ}^{ρ} √(x² + t) e(x) dx` has an analytic-plus-log germ at `0`.** Odd Taylor terms
  integrate to zero; even ones give `2 Iₙ`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Real MeasureTheory intervalIntegral Metric
open scoped Interval

namespace PlasmaLean.Kinetic.MaxGerm

open PlasmaLean.Kinetic.WellIdentities (I I0_eq In_recurrence)

/-! ### The real expansion -/

/-- Analytic part of `Iₙ`. -/
def P (ρ : ℝ) : ℕ → ℝ → ℝ
  | 0, t => ρ / 2 * √(ρ ^ 2 + t) + t / 2 * log (ρ + √(ρ ^ 2 + t))
  | n + 1, t => (ρ ^ (2 * n + 1) * ((ρ ^ 2 + t) * √(ρ ^ 2 + t)) -
      (2 * n + 1) * t * P ρ n t) / (2 * n + 4)

/-- Logarithmic coefficient of `Iₙ`. -/
def q : ℕ → ℝ
  | 0 => -1 / 4
  | n + 1 => -(2 * n + 1) / (2 * n + 4) * q n

theorem abs_q_le : ∀ n, |q n| ≤ 1 / 4
  | 0 => by simp only [q]; norm_num [abs_div]
  | n + 1 => by
    simp only [q]
    rw [abs_mul, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * n + 1),
      abs_of_pos (by positivity : (0 : ℝ) < 2 * n + 4)]
    have h1 := abs_q_le n
    have h2 : (2 * (n : ℝ) + 1) / (2 * n + 4) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc (2 * (n : ℝ) + 1) / (2 * n + 4) * |q n| ≤ 1 * |q n| :=
          mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
      _ ≤ 1 / 4 := by linarith

private theorem lower_lt {ρ t : ℝ} (hρ : 0 < ρ) (htρ : |t| < ρ ^ 2) : √(max (-t) 0) < ρ := by
  rw [Real.sqrt_lt' hρ]
  rcases le_or_gt 0 t with h | h
  · rw [max_eq_right (by linarith)]; positivity
  · rw [max_eq_left (by linarith)]; rw [abs_of_neg h] at htρ; exact htρ

/-- **`Iₙ(t) = Pₙ(t) + qₙ t^{n+1} log |t|`** for `0 < |t| < ρ²`. -/
theorem I_eq {ρ t : ℝ} (hρ : 0 < ρ) (ht : t ≠ 0) (htρ : |t| < ρ ^ 2) :
    ∀ n, I n ρ t = P ρ n t + q n * t ^ (n + 1) * log |t|
  | 0 => by
    rw [I0_eq ht (lower_lt hρ htρ)]
    simp only [P, q]
    ring
  | k + 1 => by
    have hrec := In_recurrence ht (lower_lt hρ htρ) (n := k + 1) (by omega)
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.add_sub_cancel, I_eq hρ ht htρ k] at hrec
    push_cast at hrec
    have hpos : (0 : ℝ) < 2 * k + 4 := by positivity
    simp only [P, q]
    have e : I (k + 1) ρ t = (ρ ^ (2 * k + 1) * ((ρ ^ 2 + t) * √(ρ ^ 2 + t)) -
        (2 * (k + 1) - 1) * t * (P ρ k t + q k * t ^ (k + 1) * log |t|)) / (2 * k + 4) := by
      rw [eq_div_iff hpos.ne', ← hrec]; ring
    rw [e]
    field_simp
    ring

/-! ### The holomorphic extension -/

/-- `√(ρ² + z)` (principal branch). -/
def S (ρ : ℝ) (z : ℂ) : ℂ := ((ρ : ℂ) ^ 2 + z) ^ (1 / 2 : ℂ)

/-- Holomorphic extension of `Pₙ`. -/
def Pc (ρ : ℝ) : ℕ → ℂ → ℂ
  | 0, z => (ρ / 2 : ℝ) * S ρ z + z / 2 * Complex.log (ρ + S ρ z)
  | n + 1, z => ((ρ ^ (2 * n + 1) : ℝ) * (((ρ : ℂ) ^ 2 + z) * S ρ z) -
      ((2 * n + 1 : ℝ) : ℂ) * z * Pc ρ n z) / ((2 * n + 4 : ℝ) : ℂ)

private theorem re_sqrt_nonneg (w : ℂ) : 0 ≤ (w ^ (1 / 2 : ℂ)).re := by
  rcases eq_or_ne w 0 with rfl | hw
  · rw [Complex.zero_cpow (by norm_num)]; simp
  rw [Complex.cpow_def_of_ne_zero hw, Complex.exp_re]
  refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_)
  · have : (Complex.log w * (1 / 2)).im = w.arg / 2 := by
      simp [Complex.log_im, div_eq_mul_inv]
    rw [this]; linarith [Complex.neg_pi_lt_arg w]
  · have : (Complex.log w * (1 / 2)).im = w.arg / 2 := by
      simp [Complex.log_im, div_eq_mul_inv]
    rw [this]; linarith [Complex.arg_le_pi w]

private theorem base_re {ρ : ℝ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) (ρ ^ 2 / 2)) :
    ρ ^ 2 / 2 < ((ρ : ℂ) ^ 2 + z).re := by
  have h1 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have h2 : ‖z‖ < ρ ^ 2 / 2 := by simpa using hz
  have : ((ρ : ℂ) ^ 2 + z).re = ρ ^ 2 + z.re := by simp [sq]
  rw [this]; linarith [neg_abs_le z.re]

private theorem base_slit {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (ρ ^ 2 / 2)) :
    (ρ : ℂ) ^ 2 + z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [base_re hz, sq_pos_of_pos hρ]))

private theorem log_slit {ρ : ℝ} (hρ : 0 < ρ) (z : ℂ) : (ρ : ℂ) + S ρ z ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  have := re_sqrt_nonneg ((ρ : ℂ) ^ 2 + z)
  simp only [Complex.add_re, Complex.ofReal_re, S]
  linarith

theorem S_differentiableAt {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (ρ ^ 2 / 2)) :
    DifferentiableAt ℂ (S ρ) z :=
  (differentiableAt_const _ |>.add differentiableAt_id).cpow (differentiableAt_const _)
    (base_slit hρ hz)

theorem Pc_differentiableOn {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ n, DifferentiableOn ℂ (Pc ρ n) (ball (0 : ℂ) (ρ ^ 2 / 2))
  | 0 => fun z hz => by
    have hS := S_differentiableAt hρ hz
    have hlog : DifferentiableAt ℂ (fun w => Complex.log (ρ + S ρ w)) z :=
      (differentiableAt_const _ |>.add hS).clog (log_slit hρ z)
    exact (((differentiableAt_const _).mul hS).add
      ((differentiableAt_id.div_const _).mul hlog)).differentiableWithinAt
  | n + 1 => fun z hz => by
    have hS := S_differentiableAt hρ hz
    have hP := (Pc_differentiableOn hρ n z hz).differentiableAt (isOpen_ball.mem_nhds hz)
    exact (((differentiableAt_const _).mul (((differentiableAt_const _).add
      differentiableAt_id).mul hS)).sub (((differentiableAt_const _).mul
      differentiableAt_id).mul hP)).div_const _ |>.differentiableWithinAt

/-- On the real segment `Pc` is `P`. -/
theorem Pc_real {ρ : ℝ} (hρ : 0 < ρ) {t : ℝ} (ht : 0 < ρ ^ 2 + t) :
    ∀ n, Pc ρ n t = (P ρ n t : ℂ) := by
  have hS : S ρ t = ((√(ρ ^ 2 + t) : ℝ) : ℂ) := by
    rw [S, Real.sqrt_eq_rpow, Complex.ofReal_cpow ht.le]
    push_cast; rfl
  intro n
  induction n with
  | zero =>
    have hpos : 0 < ρ + √(ρ ^ 2 + t) := by positivity
    simp only [Pc, P, hS]
    rw [← Complex.ofReal_add, ← Complex.ofReal_log hpos.le]
    push_cast; ring
  | succ n ih =>
    simp only [Pc, P, hS, ih]
    push_cast; ring

/-- **Geometric bound** for the holomorphic parts on `|z| ≤ ρ²/4`. -/
theorem Pc_bound {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ K, 0 ≤ K ∧ ∀ n, ∀ z ∈ closedBall (0 : ℂ) (ρ ^ 2 / 4), ‖Pc ρ n z‖ ≤ K * ρ ^ (2 * n) := by
  have hsub : closedBall (0 : ℂ) (ρ ^ 2 / 4) ⊆ ball 0 (ρ ^ 2 / 2) :=
    closedBall_subset_ball (by nlinarith [sq_pos_of_pos hρ])
  have hcont0 : ContinuousOn (Pc ρ 0) (closedBall 0 (ρ ^ 2 / 4)) :=
    ((Pc_differentiableOn hρ 0).mono hsub).continuousOn
  have hcont1 : ContinuousOn (fun z => ((ρ : ℂ) ^ 2 + z) * S ρ z) (closedBall 0 (ρ ^ 2 / 4)) :=
    fun z hz => ((continuousAt_const.add continuousAt_id).mul
      (S_differentiableAt hρ (hsub hz)).continuousAt).continuousWithinAt
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : ℂ) _).exists_bound_of_continuousOn hcont0
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : ℂ) _).exists_bound_of_continuousOn hcont1
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) (ρ ^ 2 / 4) := mem_closedBall_self (by positivity)
  have hM0n : 0 ≤ M0 := (norm_nonneg _).trans (hM0 0 h0)
  have hM1n : 0 ≤ M1 := (norm_nonneg _).trans (hM1 0 h0)
  refine ⟨M0 + M1 / ρ, by positivity, fun n => ?_⟩
  induction n with
  | zero =>
    intro z hz
    simp only [mul_zero, pow_zero, mul_one]
    linarith [hM0 z hz, div_nonneg hM1n hρ.le]
  | succ n ih =>
    intro z hz
    set K := M0 + M1 / ρ
    have hK : 0 ≤ K := by positivity
    have hz' : ‖z‖ ≤ ρ ^ 2 / 4 := by simpa using hz
    have hn4 : (0 : ℝ) < 2 * n + 4 := by positivity
    simp only [Pc]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hn4.le, div_le_iff₀ hn4]
    have e1 : ‖((ρ ^ (2 * n + 1) : ℝ) : ℂ) * (((ρ : ℂ) ^ 2 + z) * S ρ z)‖ ≤
        ρ ^ (2 * n + 1) * M1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hM1 z hz) (by positivity)
    have e2 : ‖((2 * n + 1 : ℝ) : ℂ) * z * Pc ρ n z‖ ≤
        (2 * n + 1) * (ρ ^ 2 / 4) * (K * ρ ^ (2 * n)) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      gcongr
      exact ih z hz
    have e3 : ρ ^ (2 * n + 1) * M1 ≤ K * ρ ^ (2 * (n + 1)) := by
      have : M1 = ρ * (M1 / ρ) := by field_simp
      calc ρ ^ (2 * n + 1) * M1 = ρ ^ (2 * (n + 1)) * (M1 / ρ) := by
            rw [this, show 2 * (n + 1) = (2 * n + 1) + 1 by ring, pow_succ]; field_simp; ring
        _ ≤ ρ ^ (2 * (n + 1)) * K := by
            gcongr; linarith
        _ = K * ρ ^ (2 * (n + 1)) := by ring
    have e4 : (2 * n + 1) * (ρ ^ 2 / 4) * (K * ρ ^ (2 * n)) ≤
        (2 * n + 3) * (K * ρ ^ (2 * (n + 1))) := by
      rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]
      have : 0 ≤ K * ρ ^ (2 * n) * ρ ^ 2 := by positivity
      nlinarith
    calc ‖_ - _‖ ≤ _ := norm_sub_le _ _
      _ ≤ ρ ^ (2 * n + 1) * M1 + (2 * n + 1) * (ρ ^ 2 / 4) * (K * ρ ^ (2 * n)) :=
          add_le_add e1 e2
      _ ≤ K * ρ ^ (2 * (n + 1)) + (2 * n + 3) * (K * ρ ^ (2 * (n + 1))) := add_le_add e3 e4
      _ = K * ρ ^ (2 * (n + 1)) * (2 * n + 4) := by ring

/-! ### Summing the Taylor series of the density -/

private theorem odd_int (ρ t : ℝ) (n : ℕ) :
    ∫ x in -ρ..ρ, x ^ (2 * n + 1) * √(x ^ 2 + t) = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -ρ) (b := ρ)
    (f := fun x => x ^ (2 * n + 1) * √(x ^ 2 + t))
  simp only [neg_neg, Odd.neg_pow (odd_two_mul_add_one n), neg_sq, neg_mul,
    intervalIntegral.integral_neg] at h
  linarith

private theorem even_int (ρ t : ℝ) (n : ℕ) :
    ∫ x in -ρ..ρ, x ^ (2 * n) * √(x ^ 2 + t) = 2 * I n ρ t := by
  set f : ℝ → ℝ := fun x => x ^ (2 * n) * √(x ^ 2 + t) with hf
  have hc : Continuous f := by
    simp only [hf]; fun_prop
  have hneg : ∫ x in -ρ..0, f x = ∫ x in (0 : ℝ)..ρ, f x := by
    have h := intervalIntegral.integral_comp_neg (a := -ρ) (b := 0) (f := f)
    simp only [neg_neg, neg_zero] at h
    rw [← h]
    refine integral_congr fun x _ => ?_
    simp only [hf, Even.neg_pow (even_two_mul n), neg_sq]
  have h0 : ∫ x in (0 : ℝ)..ρ, f x = I n ρ t := by
    rw [I, ← integral_add_adjacent_intervals (b := √(max (-t) 0)) (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
    have hz : ∫ x in (0 : ℝ)..√(max (-t) 0), f x = 0 := by
      rcases le_or_gt 0 t with ht | ht
      · rw [max_eq_right (by linarith), Real.sqrt_zero, integral_same]
      · rw [max_eq_left (by linarith)]
        refine (integral_congr fun x hx => ?_).trans integral_zero
        rw [uIcc_of_le (Real.sqrt_nonneg _)] at hx
        have h1 : x ^ 2 ≤ -t := by
          have := pow_le_pow_left₀ hx.1 hx.2 2
          rwa [Real.sq_sqrt (by linarith)] at this
        simp only [hf, Real.sqrt_eq_zero'.mpr (by linarith : x ^ 2 + t ≤ 0), mul_zero]
    rw [hz, zero_add]
  rw [← integral_add_adjacent_intervals (b := 0) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), hneg, h0]
  ring

/-- The window action at an interior maximum, in the Morse coordinate. -/
def M (ρ : ℝ) (e : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x in -ρ..ρ, √(x ^ 2 + t) * e x

/-- The logarithmic coefficient of `M ρ e`, from the power series `p` of `e`. -/
def Vser (p : FormalMultilinearSeries ℝ ℝ ℝ) (t : ℝ) : ℝ :=
  ∑' n, 2 * p.coeff (2 * n) * q n * t ^ (n + 1)

/-- A series of holomorphic functions, uniformly summable on a disc and real on the real
segment, sums to a real-analytic function. -/
private theorem analyticAt_tsum {F : ℕ → ℂ → ℂ} {f : ℕ → ℝ → ℝ} {u : ℕ → ℝ} {R : ℝ}
    (hR : 0 < R) (hu : Summable u) (hF : ∀ n, DifferentiableOn ℂ (F n) (ball 0 R))
    (hb : ∀ n, ∀ z ∈ ball (0 : ℂ) R, ‖F n z‖ ≤ u n)
    (hre : ∀ n, ∀ t : ℝ, |t| < R → F n t = f n t) :
    AnalyticAt ℝ (fun t => ∑' n, f n t) 0 := by
  have hd := Complex.differentiableOn_tsum_of_summable_norm hu hF isOpen_ball hb
  have ha : AnalyticAt ℂ (fun z => ∑' n, F n z) ((0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_zero]; exact hd.analyticAt (ball_mem_nhds 0 hR)
  refine AnalyticAction.analyticAt_real_of_complex ha ?_
  filter_upwards [Ioo_mem_nhds (show -R < 0 by linarith) hR] with t ht
  have htR : |t| < R := abs_lt.mpr ht
  simp only [hre _ t htR, ← Complex.ofReal_tsum, Complex.ofReal_re]

/-- **The log-analytic expansion of a symmetric window at an interior maximum.** If the density
`e` has the power series `p` at `0`, then for every small `ρ > 0` the window action `M ρ e` is
`U(t) + Vser p (t) log |t|` near `t = 0`, with `U` analytic and the explicit logarithmic
coefficient `Vser p (t) = ∑ 2 aₙ qₙ t^{n+1}`, `aₙ` the even Taylor coefficients of `e`. -/
theorem maxPiece_expansion {e : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ} {r : ENNReal}
    (hp : HasFPowerSeriesOnBall e p 0 r) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ < ρ₀ → ∃ U : ℝ → ℝ, AnalyticAt ℝ U 0 ∧ AnalyticAt ℝ (Vser p) 0 ∧
      ∀ᶠ t in 𝓝[≠] 0, M ρ e t = U t + Vser p t * log |t| := by
  obtain ⟨R, hR0, hRr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hR : (0 : ℝ) < R := by exact_mod_cast hR0
  refine ⟨R, hR, fun ρ hρ hρR => ?_⟩
  set a : ℕ → ℝ := fun k => p.coeff k with ha
  obtain ⟨C, -, hC⟩ := p.norm_mul_pow_le_of_lt_radius (hRr.trans_le hp.r_le)
  have hcoef : ∀ k, |a k| * (R : ℝ) ^ k ≤ C := fun k => by
    have := hC k
    rwa [FormalMultilinearSeries.norm_apply_eq_norm_coef, Real.norm_eq_abs] at this
  -- summability of `|a k| ρ^k`
  have hv : Summable fun k => |a k| * ρ ^ k := by
    have hs0 : 0 ≤ ρ / R := by positivity
    have hs1 : ρ / R < 1 := (div_lt_one hR).mpr hρR
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      ((summable_geometric_of_lt_one hs0 hs1).mul_left C)
    calc |a k| * ρ ^ k = (|a k| * (R : ℝ) ^ k) * (ρ / R) ^ k := by
          rw [div_pow]; field_simp
      _ ≤ C * (ρ / R) ^ k := by gcongr; exact hcoef k
  set w : ℕ → ℝ := fun n => |a (2 * n)| * ρ ^ (2 * n) with hw
  have hw_sum : Summable w := hv.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have hw0 : ∀ n, 0 ≤ w n := fun n => by positivity
  -- the Taylor series on the window
  have hser : ∀ x : ℝ, |x| ≤ ρ → HasSum (fun k => a k * x ^ k) (e x) := by
    intro x hx
    have hmem : x ∈ Metric.eball (0 : ℝ) r := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _) |>.mpr
        (hx.trans_lt hρR) |>.trans_le (by rw [ENNReal.ofReal_coe_nnreal])).trans hRr
    have hs := hp.hasSum hmem
    rw [zero_add] at hs
    refine hs.congr_fun fun k => ?_
    simp [ha, mul_comm]
  -- interchange of sum and integral
  have hint : ∀ t, HasSum (fun k => ∫ x in -ρ..ρ, √(x ^ 2 + t) * (a k * x ^ k))
      (∫ x in -ρ..ρ, √(x ^ 2 + t) * e x) := by
    intro t
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k _ => |a k| * ρ ^ k * √(ρ ^ 2 + |t|)) (fun k => ?_) (fun k => ?_) ?_ ?_ ?_
    · exact (by fun_prop : Continuous fun x : ℝ => √(x ^ 2 + t) * (a k * x ^ k))
        |>.aestronglyMeasurable
    · refine Eventually.of_forall fun x hx => ?_
      have hx' : |x| ≤ ρ := by
        rw [uIoc_of_le (by linarith)] at hx
        exact abs_le.mpr ⟨hx.1.le, hx.2⟩
      have hx2 : x ^ 2 ≤ ρ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx' 2
      rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      have h1 : √(x ^ 2 + t) ≤ √(ρ ^ 2 + |t|) :=
        Real.sqrt_le_sqrt (by linarith [le_abs_self t])
      have h2 : |x| ^ k ≤ ρ ^ k := pow_le_pow_left₀ (abs_nonneg _) hx' k
      calc √(x ^ 2 + t) * (|a k| * |x| ^ k) ≤ √(ρ ^ 2 + |t|) * (|a k| * ρ ^ k) := by
            gcongr
        _ = |a k| * ρ ^ k * √(ρ ^ 2 + |t|) := by ring
    · exact Eventually.of_forall fun x _ => hv.mul_right _
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun x hx => by
        have hx' : |x| ≤ ρ := by
          rw [uIoc_of_le (by linarith)] at hx
          exact abs_le.mpr ⟨hx.1.le, hx.2⟩
        exact (hser x hx').mul_left _
  -- reduction to the even integrals
  have hM : ∀ t, |t| < ρ ^ 2 →
      HasSum (fun n => 2 * a (2 * n) * I n ρ t) (∫ x in -ρ..ρ, √(x ^ 2 + t) * e x) := by
    intro t ht
    have h1 := hint t
    have hk : ∀ k, ∫ x in -ρ..ρ, √(x ^ 2 + t) * (a k * x ^ k) =
        a k * ∫ x in -ρ..ρ, x ^ k * √(x ^ 2 + t) := by
      intro k; rw [← intervalIntegral.integral_const_mul]; refine integral_congr fun x _ => ?_; ring
    simp only [hk] at h1
    have hodd : ∀ k ∉ Set.range (fun n : ℕ => 2 * n),
        a k * ∫ x in -ρ..ρ, x ^ k * √(x ^ 2 + t) = 0 := by
      intro k hk
      obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := by
        rcases Nat.even_or_odd' k with ⟨m, hm | hm⟩
        · exact absurd ⟨m, hm.symm⟩ hk
        · exact ⟨m, hm⟩
      rw [odd_int, mul_zero]
    have h2 := ((mul_right_injective₀ (two_ne_zero' ℕ)).hasSum_iff hodd).mpr h1
    refine h2.congr_fun fun n => ?_
    simp only [Function.comp_apply, even_int]
    ring
  -- the holomorphic bounds
  obtain ⟨K, hK0, hK⟩ := Pc_bound hρ
  have hρ4 : 0 < ρ ^ 2 / 4 := by positivity
  have hball : ball (0 : ℂ) (ρ ^ 2 / 4) ⊆ closedBall 0 (ρ ^ 2 / 4) := ball_subset_closedBall
  have hball2 : ball (0 : ℂ) (ρ ^ 2 / 4) ⊆ ball 0 (ρ ^ 2 / 2) :=
    ball_subset_ball (by linarith)
  set U : ℝ → ℝ := fun t => ∑' n, 2 * a (2 * n) * P ρ n t with hU
  set V : ℝ → ℝ := fun t => ∑' n, 2 * a (2 * n) * q n * t ^ (n + 1) with hV
  have hUa : AnalyticAt ℝ U 0 := by
    refine analyticAt_tsum (F := fun n z => ((2 * a (2 * n) : ℝ) : ℂ) * Pc ρ n z)
      (u := fun n => 2 * K * w n) hρ4 ((hw_sum.mul_left _)) (fun n => ?_) (fun n z hz => ?_)
      (fun n t ht => ?_)
    · exact ((Pc_differentiableOn hρ n).mono hball2).const_mul _
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]
      calc 2 * |a (2 * n)| * ‖Pc ρ n z‖ ≤ 2 * |a (2 * n)| * (K * ρ ^ (2 * n)) := by
            gcongr; exact hK n z (hball hz)
        _ = 2 * K * w n := by simp only [hw]; ring
    · have : 0 < ρ ^ 2 + t := by linarith [neg_abs_le t]
      simp only [Pc_real hρ this]; push_cast; ring
  have hVa : AnalyticAt ℝ V 0 := by
    refine analyticAt_tsum (F := fun n z => ((2 * a (2 * n) * q n : ℝ) : ℂ) * z ^ (n + 1))
      (u := fun n => w n * ρ ^ 2 / 2) hρ4 ((hw_sum.mul_right _).div_const _)
      (fun n => by fun_prop) (fun n z hz => ?_) (fun n t ht => by push_cast; ring)
    have hz' : ‖z‖ ≤ ρ ^ 2 := by
      have : ‖z‖ < ρ ^ 2 / 4 := by simpa using hz
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, abs_mul, abs_mul, abs_two]
    have hq := abs_q_le n
    have hzp : ‖z‖ ^ (n + 1) ≤ ρ ^ (2 * n) * ρ ^ 2 := by
      calc ‖z‖ ^ (n + 1) ≤ (ρ ^ 2) ^ (n + 1) := pow_le_pow_left₀ (norm_nonneg _) hz' _
        _ = ρ ^ (2 * n) * ρ ^ 2 := by ring
    calc 2 * |a (2 * n)| * |q n| * ‖z‖ ^ (n + 1) ≤
        2 * |a (2 * n)| * (1 / 4) * (ρ ^ (2 * n) * ρ ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hq (by positivity)) hzp (by positivity)
            (by positivity)
      _ = w n * ρ ^ 2 / 2 := by simp only [hw]; ring
  refine ⟨U, hUa, hVa, ?_⟩
  have hI : Ioo (-(ρ ^ 2 / 4)) (ρ ^ 2 / 4) ∈ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) hρ4)
  filter_upwards [hI, self_mem_nhdsWithin] with t ht (ht0 : t ≠ 0)
  have htR : |t| < ρ ^ 2 / 4 := abs_lt.mpr ht
  have htρ : |t| < ρ ^ 2 := by linarith
  have hpos : 0 < ρ ^ 2 + t := by linarith [neg_abs_le t]
  have hPs : Summable fun n => 2 * a (2 * n) * P ρ n t := by
    refine Summable.of_norm_bounded (hw_sum.mul_left (2 * K)) fun n => ?_
    have hmem : (t : ℂ) ∈ closedBall (0 : ℂ) (ρ ^ 2 / 4) := by
      rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      exact htR.le
    have h1 := hK n t hmem
    rw [Pc_real hρ hpos, Complex.norm_real] at h1
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
    rw [Real.norm_eq_abs] at h1
    calc 2 * |a (2 * n)| * |P ρ n t| ≤ 2 * |a (2 * n)| * (K * ρ ^ (2 * n)) := by gcongr
      _ = 2 * K * w n := by simp only [hw]; ring
  have hQs : Summable fun n => 2 * a (2 * n) * q n * t ^ (n + 1) := by
    refine Summable.of_norm_bounded ((hw_sum.mul_right (ρ ^ 2)).div_const 2) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_two, abs_pow]
    have hq := abs_q_le n
    have hzp : |t| ^ (n + 1) ≤ ρ ^ (2 * n) * ρ ^ 2 := by
      calc |t| ^ (n + 1) ≤ (ρ ^ 2) ^ (n + 1) := pow_le_pow_left₀ (abs_nonneg _) htρ.le _
        _ = ρ ^ (2 * n) * ρ ^ 2 := by ring
    calc 2 * |a (2 * n)| * |q n| * |t| ^ (n + 1) ≤
        2 * |a (2 * n)| * (1 / 4) * (ρ ^ (2 * n) * ρ ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hq (by positivity)) hzp (by positivity)
            (by positivity)
      _ = w n * ρ ^ 2 / 2 := by simp only [hw]; ring
  have hsum : HasSum (fun n => 2 * a (2 * n) * I n ρ t) (U t + V t * log |t|) := by
    refine (hPs.hasSum.add (hQs.hasSum.mul_right (log |t|))).congr_fun fun n => ?_
    rw [I_eq hρ ht0 htρ n]; ring
  exact (hM t htρ).unique hsum

/-- **The log-analytic germ of a symmetric window at an interior maximum.** -/
theorem maxPiece_logGerm {e : ℝ → ℝ} (he : AnalyticAt ℝ e 0) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ < ρ₀ →
      LogGerm.HasLogGerm (fun t => ∫ x in -ρ..ρ, √(x ^ 2 + t) * e x) 0 := by
  obtain ⟨p, r, hp⟩ := he
  obtain ⟨ρ₀, hρ₀, h⟩ := maxPiece_expansion hp
  refine ⟨ρ₀, hρ₀, fun ρ hρ hρρ => ?_⟩
  obtain ⟨U, hU, hV, heq⟩ := h ρ hρ hρρ
  exact ⟨U, Vser p, hU, hV, by simpa only [zero_add, M] using heq⟩

/-! ### Reading the density back from the logarithmic coefficient -/

theorem q_ne_zero : ∀ n, q n ≠ 0
  | 0 => by simp only [q]; norm_num
  | n + 1 => by
    simp only [q]
    exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr (by positivity)) (by positivity))
      (q_ne_zero n)

/-- **A vanishing logarithmic coefficient kills the even Taylor coefficients.** -/
theorem coeff_even_eq_zero {e : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ} {r : ENNReal}
    (hp : HasFPowerSeriesOnBall e p 0 r) (hV : ∀ᶠ t in 𝓝 0, Vser p t = 0) :
    ∀ n, p.coeff (2 * n) = 0 := by
  obtain ⟨R, hR0, hRr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hR : (0 : ℝ) < R := by exact_mod_cast hR0
  obtain ⟨C, hC0, hC⟩ := p.norm_mul_pow_le_of_lt_radius (hRr.trans_le hp.r_le)
  set c : ℕ → ℝ := fun n => if n = 0 then 0 else 2 * p.coeff (2 * (n - 1)) * q (n - 1) with hc
  set Q := FormalMultilinearSeries.ofScalars ℝ c with hQ
  -- the radius of `Q` is at least `R²`
  have hrad : ((R ^ 2 : NNReal) : ENNReal) ≤ Q.radius := by
    refine Q.le_radius_of_bound (C * R ^ 2) fun n => ?_
    rw [hQ, FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
    rcases n with _ | n
    · simp only [hc, ite_true, abs_zero, pow_zero, mul_one]; positivity
    · simp only [hc, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, NNReal.coe_pow]
      have h1 := hC (2 * n)
      rw [FormalMultilinearSeries.norm_apply_eq_norm_coef, Real.norm_eq_abs] at h1
      have hq := abs_q_le n
      rw [abs_mul, abs_mul, abs_two]
      calc 2 * |p.coeff (2 * n)| * |q n| * ((R : ℝ) ^ 2) ^ (n + 1)
          ≤ 2 * |p.coeff (2 * n)| * (1 / 4) * ((R : ℝ) ^ 2) ^ (n + 1) := by gcongr
        _ = (|p.coeff (2 * n)| * (R : ℝ) ^ (2 * n)) * (R ^ 2 / 2) := by ring
        _ ≤ C * (R ^ 2 / 2) := by gcongr
        _ ≤ C * R ^ 2 := by nlinarith [sq_nonneg (R : ℝ)]
  have hQpos : 0 < Q.radius := by
    refine lt_of_lt_of_le ?_ hrad
    rw [ENNReal.coe_pos]; exact pow_pos (ENNReal.coe_pos.mp hR0) 2
  have hQs := Q.hasFPowerSeriesOnBall hQpos
  -- `Q.sum = Vser p` near `0`
  have hsum : ∀ᶠ t in 𝓝 (0 : ℝ), Q.sum t = Vser p t := by
    have hmem : Metric.eball (0 : ℝ) Q.radius ∈ 𝓝 (0 : ℝ) :=
      Metric.isOpen_eball.mem_nhds (Metric.mem_eball_self hQpos)
    filter_upwards [hmem] with t ht
    have hs := hQs.hasSum ht
    rw [zero_add] at hs
    have hs' : HasSum (fun n => c n * t ^ n) (Q.sum t) := by
      refine hs.congr_fun fun n => ?_
      rw [hQ, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    rw [← hs'.tsum_eq, hs'.summable.tsum_eq_zero_add]
    simp only [hc, ite_true, zero_mul, zero_add, Nat.add_one_ne_zero, ite_false,
      Nat.add_sub_cancel, Vser]
  have hzero : Q = 0 :=
    hQs.hasFPowerSeriesAt.eq_zero_of_eventually (by
      filter_upwards [hsum, hV] with t h1 h2; rw [h1, h2]; rfl)
  intro n
  have hcn : c (n + 1) = 0 := by
    have := congrArg (fun Q : FormalMultilinearSeries ℝ ℝ ℝ => Q.coeff (n + 1)) hzero
    simp only [hQ, FormalMultilinearSeries.coeff_ofScalars] at this
    rw [this]; rfl
  have hcs : c (n + 1) = 2 * p.coeff (2 * n) * q n := by
    simp only [hc, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
  rw [hcs] at hcn
  rcases mul_eq_zero.mp hcn with h | h
  · rcases mul_eq_zero.mp h with h' | h'
    · norm_num at h'
    · exact h'
  · exact absurd h (q_ne_zero n)

/-- Vanishing even Taylor coefficients make the function odd on its disc. -/
theorem odd_of_coeff_even {e : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ} {r : ENNReal}
    (hp : HasFPowerSeriesOnBall e p 0 r) (h : ∀ n, p.coeff (2 * n) = 0) {x : ℝ}
    (hx : x ∈ Metric.eball (0 : ℝ) r) : e x + e (-x) = 0 := by
  have hx' : -x ∈ Metric.eball (0 : ℝ) r := by
    rw [Metric.mem_eball, edist_zero_right] at *
    rwa [eNorm_neg]
  have h1 := hp.hasSum hx
  have h2 := hp.hasSum hx'
  rw [zero_add] at h1 h2
  have h3 := h1.add h2
  have h0 : HasSum (fun n => p n (fun _ => x) + p n (fun _ => -x)) 0 := by
    refine (hasSum_zero).congr_fun fun n => ?_
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff,
      FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, smul_eq_mul]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [h m]; ring
    · rw [Odd.neg_pow (odd_two_mul_add_one m)]; ring
  exact h3.unique h0

/-- An even weight against an odd density integrates to zero. -/
theorem integral_even_mul_odd {f e : ℝ → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hf : ∀ x, f (-x) = f x)
    (he : ∀ x ∈ Icc (-ρ) ρ, e (-x) = -e x) : ∫ x in -ρ..ρ, f x * e x = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -ρ) (b := ρ) (f := fun x => f x * e x)
  simp only [neg_neg] at h
  have h2 : ∫ x in -ρ..ρ, f (-x) * e (-x) = -∫ x in -ρ..ρ, f x * e x := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by linarith)] at hx
    simp only [hf, he x hx]; ring
  linarith

/-- An even weight sees only the even part of the density. -/
theorem integral_even_eq {f e₁ e₂ : ℝ → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hf : ∀ x, f (-x) = f x)
    (h : ∀ x ∈ Icc (-ρ) ρ, e₁ x + e₁ (-x) = e₂ x + e₂ (-x))
    (hi₁ : IntervalIntegrable (fun x => f x * e₁ x) volume (-ρ) ρ)
    (hi₂ : IntervalIntegrable (fun x => f x * e₂ x) volume (-ρ) ρ) :
    ∫ x in -ρ..ρ, f x * e₁ x = ∫ x in -ρ..ρ, f x * e₂ x := by
  have hd := integral_even_mul_odd (e := fun x => e₁ x - e₂ x) hρ hf fun x hx => by
    have := h x hx; linarith
  have hsub := intervalIntegral.integral_sub hi₁ hi₂
  have : ∫ x in -ρ..ρ, (f x * e₁ x - f x * e₂ x) = ∫ x in -ρ..ρ, f x * (e₁ x - e₂ x) :=
    intervalIntegral.integral_congr fun x _ => by ring
  linarith

/-- **The max event.** If, for arbitrarily small windows, the difference of two window actions
plus an analytic function vanishes just above `0`, then the two densities have the same even
part near `0`. -/
theorem even_eq_of_window {e₁ e₂ : ℝ → ℝ} (h₁ : AnalyticAt ℝ e₁ 0) (h₂ : AnalyticAt ℝ e₂ 0)
    (hdec : ∀ ρ₀ > 0, ∃ ρ, 0 < ρ ∧ ρ < ρ₀ ∧ ∃ R : ℝ → ℝ, AnalyticAt ℝ R 0 ∧
      ∀ᶠ t in 𝓝[>] 0, R t + (M ρ e₁ t - M ρ e₂ t) = 0) :
    ∀ᶠ x in 𝓝 0, e₁ x + e₁ (-x) = e₂ x + e₂ (-x) := by
  obtain ⟨p₁, r₁, hp₁⟩ := h₁
  obtain ⟨p₂, r₂, hp₂⟩ := h₂
  have hr : 0 < min r₁ r₂ := lt_min hp₁.r_pos hp₂.r_pos
  have hp := (hp₁.mono hr (min_le_left _ _)).sub (hp₂.mono hr (min_le_right _ _))
  obtain ⟨R', hR'0, hR'r⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr
  have hR' : (0 : ℝ) < R' := by exact_mod_cast hR'0
  obtain ⟨ρ₀, hρ₀, hexp⟩ := maxPiece_expansion hp
  obtain ⟨ρ, hρ, hρρ, R, hRa, hR⟩ := hdec (min ρ₀ R') (lt_min hρ₀ hR')
  obtain ⟨U, hU, hV, heq⟩ := hexp ρ hρ (hρρ.trans_le (min_le_left _ _))
  have hρR : ρ < R' := hρρ.trans_le (min_le_right _ _)
  have hball : ∀ x ∈ uIcc (-ρ) ρ, x ∈ Metric.eball (0 : ℝ) (min r₁ r₂) := by
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _) |>.mpr
      ((abs_le.mpr ⟨hx.1, hx.2⟩).trans_lt hρR) |>.trans_le
      (by rw [ENNReal.ofReal_coe_nnreal])).trans hR'r
  have hc₁ : ContinuousOn e₁ (uIcc (-ρ) ρ) :=
    (hp₁.mono hr (min_le_left _ _)).continuousOn.mono hball
  have hc₂ : ContinuousOn e₂ (uIcc (-ρ) ρ) :=
    (hp₂.mono hr (min_le_right _ _)).continuousOn.mono hball
  have hsq : ∀ t, Continuous fun x : ℝ => √(x ^ 2 + t) := fun t => by fun_prop
  have hMd : ∀ t, M ρ e₁ t - M ρ e₂ t = M ρ (e₁ - e₂) t := by
    intro t
    have hsub := intervalIntegral.integral_sub (f := fun x => √(x ^ 2 + t) * e₁ x)
      (g := fun x => √(x ^ 2 + t) * e₂ x) (μ := volume) (a := -ρ) (b := ρ)
      (((hsq t).continuousOn.mul hc₁).intervalIntegrable)
      (((hsq t).continuousOn.mul hc₂).intervalIntegrable)
    rw [M, M, M, ← hsub]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [Pi.sub_apply]; ring
  have hlog : ∀ᶠ t in 𝓝[>] (0 : ℝ), (R t + U t) + Vser (p₁ - p₂) t * log t = 0 := by
    filter_upwards [hR, heq.filter_mono (nhdsWithin_mono _ fun _ ht => ne_of_gt ht),
      self_mem_nhdsWithin] with t h1 h2 (h3 : 0 < t)
    rw [hMd, h2, abs_of_pos h3] at h1
    linarith
  obtain ⟨-, hV0⟩ := LogGerm.logGerm_eq_zero (hRa.add hU) hV hlog
  have hcoef := coeff_even_eq_zero hp hV0
  have hmem : Metric.eball (0 : ℝ) (min r₁ r₂) ∈ 𝓝 (0 : ℝ) :=
    Metric.isOpen_eball.mem_nhds (Metric.mem_eball_self hr)
  filter_upwards [hmem] with x hx
  have := odd_of_coeff_even hp hcoef hx
  simp only [Pi.sub_apply] at this
  linarith

/-- Equal even parts give equal window actions. -/
theorem M_eq_of_even {e₁ e₂ : ℝ → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hc₁ : ContinuousOn e₁ (Icc (-ρ) ρ)) (hc₂ : ContinuousOn e₂ (Icc (-ρ) ρ))
    (h : ∀ x ∈ Icc (-ρ) ρ, e₁ x + e₁ (-x) = e₂ x + e₂ (-x)) (t : ℝ) :
    M ρ e₁ t = M ρ e₂ t := by
  have hsq : Continuous fun x : ℝ => √(x ^ 2 + t) := by fun_prop
  have hI : uIcc (-ρ) ρ = Icc (-ρ) ρ := uIcc_of_le (by linarith)
  exact integral_even_eq hρ (fun x => by simp only [neg_sq]) h
    ((hsq.continuousOn.mul hc₁).intervalIntegrable_of_Icc (by linarith))
    ((hsq.continuousOn.mul hc₂).intervalIntegrable_of_Icc (by linarith))

end PlasmaLean.Kinetic.MaxGerm
