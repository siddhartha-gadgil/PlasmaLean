/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Elementary identities of the geometric arguments on wells (Q-37(b), N-219, N-220)

Source: "Proofs for PlasmaLean" (15 December 2026), Q-37(b), pp. 17–30, assessed in N-220.

* `beta_kernel`: `∫_t^h ((u − t)(h − u))^{−1/2} du = π`, the inner integral of the layer-cake
  identity `A²L = π ∫L`.
* `I0_eq`, `In_recurrence`: at an interior maximum, `Iₙ(t) = ∫_{√((−t)₊)}^ρ x^{2n} √(x² + t) dx`
  has `I₀ = ½ρ√(ρ²+t) + ½ t log(ρ + √(ρ²+t)) − ¼ t log|t|` and
  `(2n + 2) Iₙ = ρ^{2n−1}(ρ² + t)^{3/2} − (2n − 1) t I_{n−1}`.
* `c_beta_eq`: `Γ(β)Γ(−γ)/Γ(−1/2) = B(β, 3/2)/sin(πγ)` for `γ = β + 1/2` nonintegral.
* `reference_slope_le`: `|b₀′| ≤ π(H − m)/T` for `b₀ = m + (H − m) cos²(πs/T)`.
* `regional_constant`: `k η²/(2C) = k³ r²/(128 C U²)` at `η = k r/(8U)`.
* QA2R appendix: `mollifier_mass`, `mollifier_D`, `mollifier_H` (radial moments of
  `315(1 − |x|²)³/(64π)`), `grad_psi_lower`, `freeze_bound`, `qa2r_bound` (`δ ≥ 5·10⁻¹⁵ r²`).
-/

@[expose] public section
noncomputable section

open Real Set intervalIntegral MeasureTheory

namespace PlasmaLean.Kinetic.WellIdentities

/-! ### The beta kernel -/

/-- **The inner integral of the layer-cake identity**: `∫_t^h du/√((u − t)(h − u)) = π`. -/
theorem beta_kernel {t h : ℝ} (hth : t < h) :
    ∫ u in t..h, 1 / √((u - t) * (h - u)) = π := by
  set w := h - t with hw
  have hw0 : 0 < w := by rw [hw]; linarith
  let F : ℝ → ℝ := fun u => arcsin ((2 * u - t - h) / w)
  have hF : ∀ u ∈ Ioo t h, HasDerivAt F (1 / √((u - t) * (h - u))) u := by
    intro u hu
    have hz : (2 * u - t - h) / w ∈ Ioo (-1) 1 := by
      constructor
      · rw [lt_div_iff₀ hw0]; linarith [hu.1]
      · rw [div_lt_iff₀ hw0]; linarith [hu.2]
    have hlin : HasDerivAt (fun u => (2 * u - t - h) / w) (2 / w) u := by
      have := (((hasDerivAt_id u).const_mul 2).sub_const t).sub_const h
      simpa using this.div_const w
    have ha := (Real.hasDerivAt_arcsin hz.1.ne' hz.2.ne).comp u hlin
    refine ha.congr_deriv ?_
    have hpos : 0 < (u - t) * (h - u) := mul_pos (by linarith [hu.1]) (by linarith [hu.2])
    have e : 1 - ((2 * u - t - h) / w) ^ 2 = 4 * ((u - t) * (h - u)) / w ^ 2 := by
      rw [hw]; field_simp; ring
    rw [e, Real.sqrt_div' _ (sq_nonneg w), Real.sqrt_sq hw0.le, Real.sqrt_mul (by norm_num),
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    field_simp
  have hcont : ContinuousOn F (Icc t h) :=
    (continuous_arcsin.comp (by fun_prop)).continuousOn
  have hnn : ∀ u ∈ Ioo t h, 0 ≤ 1 / √((u - t) * (h - u)) := fun u _ => by positivity
  have hint : IntervalIntegrable (fun u => 1 / √((u - t) * (h - u))) volume t h :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hth.le).mpr
      (integrableOn_deriv_of_nonneg hcont hF hnn)
  rw [integral_eq_sub_of_hasDerivAt_of_le hth.le hcont hF hint]
  simp only [F]
  have e1 : (2 * h - t - h) / w = 1 := by rw [hw]; field_simp; ring
  have e2 : (2 * t - t - h) / w = -1 := by rw [hw]; field_simp; ring
  rw [e1, e2, arcsin_one, arcsin_neg, arcsin_one]
  ring

/-! ### Integrals at an interior maximum -/

/-- `Iₙ(t) = ∫_{√((−t)₊)}^ρ x^{2n} √(x² + t) dx`. -/
def I (n : ℕ) (ρ t : ℝ) : ℝ := ∫ x in √(max (-t) 0)..ρ, x ^ (2 * n) * √(x ^ 2 + t)

private theorem lower_facts {ρ t : ℝ} (ht : t ≠ 0) :
    0 ≤ √(max (-t) 0) ∧ ∀ x ∈ Icc (√(max (-t) 0)) ρ, 0 ≤ x ^ 2 + t ∧
      (x ∈ Ioo (√(max (-t) 0)) ρ → 0 < x ^ 2 + t) ∧ 0 < x + √(x ^ 2 + t) := by
  set x0 := √(max (-t) 0)
  have hx0 : x0 ^ 2 = max (-t) 0 := Real.sq_sqrt (le_max_right _ _)
  refine ⟨Real.sqrt_nonneg _, fun x hx => ?_⟩
  have hx0x : x0 ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx.1 2
  have hge : 0 ≤ x ^ 2 + t := by
    have := le_max_left (-t) 0
    linarith
  refine ⟨hge, fun hx' => ?_, ?_⟩
  · have hlt : x0 ^ 2 < x ^ 2 := pow_lt_pow_left₀ hx'.1 (Real.sqrt_nonneg _) (by norm_num)
    have := le_max_left (-t) 0
    linarith
  · rcases lt_or_gt_of_ne ht with h | h
    · have hx0p : 0 < x0 := Real.sqrt_pos.mpr (lt_max_of_lt_left (by linarith))
      linarith [Real.sqrt_nonneg (x ^ 2 + t), hx.1]
    · have : 0 < √(x ^ 2 + t) := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg x])
      linarith [hx.1, Real.sqrt_nonneg (max (-t) 0)]

/-- **The closed form of `I₀`.** -/
theorem I0_eq {ρ t : ℝ} (ht : t ≠ 0) (hρ : √(max (-t) 0) < ρ) :
    I 0 ρ t = ρ / 2 * √(ρ ^ 2 + t) + t / 2 * log (ρ + √(ρ ^ 2 + t)) - t / 4 * log |t| := by
  obtain ⟨hx00, facts⟩ := lower_facts (ρ := ρ) ht
  set x0 := √(max (-t) 0) with hx0def
  let F : ℝ → ℝ := fun x => x / 2 * √(x ^ 2 + t) + t / 2 * log (x + √(x ^ 2 + t))
  have hF : ∀ x ∈ Ioo x0 ρ, HasDerivAt F (x ^ (2 * 0) * √(x ^ 2 + t)) x := by
    intro x hx
    obtain ⟨-, hpos, hlog⟩ := facts x (Ioo_subset_Icc_self hx)
    have hp := hpos hx
    have hs : HasDerivAt (fun x => √(x ^ 2 + t)) (2 * x / (2 * √(x ^ 2 + t))) x := by
      have := ((hasDerivAt_pow 2 x).add_const t).sqrt hp.ne'
      simpa using this
    have hsx := ((hasDerivAt_id x).add hs)
    have hl := hsx.log hlog.ne'
    have := (((hasDerivAt_id x).div_const 2).mul hs).add (hl.const_mul (t / 2))
    refine this.congr_deriv ?_
    have hq : 0 < √(x ^ 2 + t) := Real.sqrt_pos.mpr hp
    have hsq : √(x ^ 2 + t) ^ 2 = x ^ 2 + t := Real.sq_sqrt hp.le
    have h1 : (1 + 2 * x / (2 * √(x ^ 2 + t))) / (x + √(x ^ 2 + t)) = 1 / √(x ^ 2 + t) := by
      field_simp
      ring
    simp only [id, Pi.add_apply, pow_zero, one_mul, mul_zero]
    rw [h1]
    field_simp
    nlinarith [hsq]
  have hcont : ContinuousOn F (Icc x0 ρ) := by
    apply ContinuousOn.add (by fun_prop)
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.log (by fun_prop)
    intro x hx
    exact (facts x hx).2.2.ne'
  have hint : IntervalIntegrable (fun x => x ^ (2 * 0) * √(x ^ 2 + t)) volume x0 ρ :=
    (by fun_prop : Continuous fun x : ℝ => x ^ (2 * 0) * √(x ^ 2 + t)).intervalIntegrable _ _
  rw [I, integral_eq_sub_of_hasDerivAt_of_le hρ.le hcont hF hint]
  simp only [F]
  -- the value at the lower limit
  rcases lt_or_gt_of_ne ht with h | h
  · have hm : max (-t) 0 = -t := max_eq_left (by linarith)
    have hx0sq : x0 ^ 2 = -t := by rw [hx0def, Real.sq_sqrt (le_max_right _ _), hm]
    have hz : √(x0 ^ 2 + t) = 0 := by rw [hx0sq]; simp
    rw [hz, abs_of_neg h, add_zero, hx0def, hm, Real.log_sqrt (by linarith)]
    ring
  · have hm : max (-t) 0 = 0 := max_eq_right (by linarith)
    have hx0z : x0 = 0 := by rw [hx0def, hm, Real.sqrt_zero]
    rw [hx0z, abs_of_pos h]
    simp only [zero_div, zero_mul, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    rw [Real.log_sqrt h.le]
    ring

/-- **The recurrence** `(2n + 2) Iₙ = ρ^{2n−1}(ρ² + t)^{3/2} − (2n − 1) t I_{n−1}`, `n ≥ 1`,
with `(ρ² + t)^{3/2} = (ρ² + t)√(ρ² + t)`. -/
theorem In_recurrence {ρ t : ℝ} (ht : t ≠ 0) (hρ : √(max (-t) 0) < ρ) {n : ℕ} (hn : 1 ≤ n) :
    (2 * n + 2) * I n ρ t =
      ρ ^ (2 * n - 1) * ((ρ ^ 2 + t) * √(ρ ^ 2 + t)) - (2 * n - 1) * t * I (n - 1) ρ t := by
  obtain ⟨hx00, facts⟩ := lower_facts (ρ := ρ) ht
  set x0 := √(max (-t) 0) with hx0def
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  let F : ℝ → ℝ := fun x => x ^ (2 * k + 1) * ((x ^ 2 + t) * √(x ^ 2 + t))
  let f : ℝ → ℝ := fun x =>
    (2 * ((k : ℝ) + 1) + 2) * (x ^ (2 * (k + 1)) * √(x ^ 2 + t)) +
      (2 * ((k : ℝ) + 1) - 1) * t * (x ^ (2 * k) * √(x ^ 2 + t))
  have hF : ∀ x ∈ Ioo x0 ρ, HasDerivAt F (f x) x := by
    intro x hx
    obtain ⟨-, hpos, -⟩ := facts x (Ioo_subset_Icc_self hx)
    have hp := hpos hx
    have hs : HasDerivAt (fun x => √(x ^ 2 + t)) (2 * x / (2 * √(x ^ 2 + t))) x := by
      have := ((hasDerivAt_pow 2 x).add_const t).sqrt hp.ne'
      simpa using this
    have := (hasDerivAt_pow (2 * k + 1) x).mul
      (((hasDerivAt_pow 2 x).add_const t).mul hs)
    refine this.congr_deriv ?_
    have hq : 0 < √(x ^ 2 + t) := Real.sqrt_pos.mpr hp
    have hsq : √(x ^ 2 + t) ^ 2 = x ^ 2 + t := Real.sq_sqrt hp.le
    simp only [f, Pi.mul_apply]
    field_simp
    push_cast
    rw [hsq, pow_one, show 2 * (k + 1) = 2 * k + 2 by ring, pow_add, pow_succ]
    ring
  have hcont : ContinuousOn F (Icc x0 ρ) := by fun_prop
  have hint : IntervalIntegrable f volume x0 ρ :=
    (by fun_prop : Continuous f).intervalIntegrable _ _
  have hFT := integral_eq_sub_of_hasDerivAt_of_le hρ.le hcont hF hint
  have hsplit : ∫ x in x0..ρ, f x = (2 * ((k : ℝ) + 1) + 2) * I (k + 1) ρ t +
      (2 * ((k : ℝ) + 1) - 1) * t * I k ρ t := by
    simp only [f, I]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    · exact ((by fun_prop : Continuous fun x : ℝ => (2 * ((k : ℝ) + 1) + 2) *
        (x ^ (2 * (k + 1)) * √(x ^ 2 + t)))).intervalIntegrable _ _
    · exact ((by fun_prop : Continuous fun x : ℝ => (2 * ((k : ℝ) + 1) - 1) * t *
        (x ^ (2 * k) * √(x ^ 2 + t)))).intervalIntegrable _ _
  have hlow : F x0 = 0 := by
    simp only [F]
    rcases lt_or_gt_of_ne ht with h | h
    · have hm : max (-t) 0 = -t := max_eq_left (by linarith)
      have hx0sq : x0 ^ 2 = -t := by rw [hx0def, Real.sq_sqrt (le_max_right _ _), hm]
      rw [hx0sq]; simp
    · have hm : max (-t) 0 = 0 := max_eq_right (by linarith)
      have hx0z : x0 = 0 := by rw [hx0def, hm, Real.sqrt_zero]
      rw [hx0z]; simp
  rw [hsplit, hlow, sub_zero] at hFT
  simp only [F] at hFT
  push_cast
  rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  linarith

/-! ### The homogeneous coefficient -/

/-- Euler's beta function in Gamma form. -/
def Beta (a b : ℝ) : ℝ := Gamma a * Gamma b / Gamma (a + b)

/-- **`c_β = Γ(β)Γ(−γ)/Γ(−1/2) = B(β, 3/2)/sin(πγ)`** for `γ = β + 1/2`, `β > 0`, `sin(πγ) ≠ 0`. -/
theorem c_beta_eq {β : ℝ} (hβ : 0 < β) (hs : sin (π * (β + 1 / 2)) ≠ 0) :
    Gamma β * Gamma (-(β + 1 / 2)) / Gamma (-1 / 2) = Beta β (3 / 2) / sin (π * (β + 1 / 2)) := by
  set γ := β + 1 / 2
  have hrefl : Gamma (-γ) * Gamma (1 + γ) = -(π / sin (π * γ)) := by
    have := Real.Gamma_mul_Gamma_one_sub (-γ)
    rw [show 1 - -γ = 1 + γ by ring, mul_neg, Real.sin_neg, div_neg] at this
    exact this
  have hhalf : Gamma (1 / 2) = √π := Real.Gamma_one_half_eq
  have hneg : Gamma (1 / 2) = (-1 / 2) * Gamma (-1 / 2) := by
    have := Real.Gamma_add_one (s := -1 / 2) (by norm_num)
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at this
    exact this
  have h32 : Gamma (3 / 2) = 1 / 2 * √π := by
    have := Real.Gamma_add_one (s := 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, hhalf] at this
    exact this
  have hγ1 : Gamma (1 + γ) = Gamma (β + 3 / 2) := by congr 1; ring
  have hGpos : 0 < Gamma (β + 3 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hπ : 0 < √π := Real.sqrt_pos.mpr pi_pos
  have hGm : Gamma (-1 / 2) = -2 * √π := by linarith
  have hGγ : Gamma (-γ) = -(π / sin (π * γ)) / Gamma (β + 3 / 2) := by
    rw [← hγ1, eq_div_iff (by rw [hγ1]; exact hGpos.ne'), hrefl]
  rw [hGγ, hGm, Beta, h32]
  have hsq : √π * √π = π := Real.mul_self_sqrt pi_pos.le
  field_simp
  rw [Real.sq_sqrt pi_pos.le]

/-! ### Constants of Parts III and IV -/

/-- `|b₀′(s)| ≤ π(H − m)/T` for `b₀(s) = m + (H − m) cos²(πs/T)`; the inverse branches have
derivatives of magnitude at least `T/(π(H − m))`. -/
theorem reference_slope_le {m H T s : ℝ} (hmH : m ≤ H) (hT : 0 < T) :
    |deriv (fun s => m + (H - m) * cos (π * s / T) ^ 2) s| ≤ π * (H - m) / T := by
  have hd : HasDerivAt (fun s => m + (H - m) * cos (π * s / T) ^ 2)
      ((H - m) * (2 * cos (π * s / T) * (-sin (π * s / T) * (π / T)))) s := by
    have hl : HasDerivAt (fun s => π * s / T) (π / T) s := by
      simpa using ((hasDerivAt_id s).const_mul π).div_const T
    have := ((hl.cos.pow 2).const_mul (H - m)).const_add m
    simpa [mul_comm, mul_assoc, mul_left_comm] using this
  rw [hd.deriv]
  have h2 : |2 * cos (π * s / T) * sin (π * s / T)| ≤ 1 := by
    rw [mul_right_comm, ← sin_two_mul]; exact abs_sin_le_one _
  have e : (H - m) * (2 * cos (π * s / T) * (-sin (π * s / T) * (π / T))) =
      -((H - m) * (π / T)) * (2 * cos (π * s / T) * sin (π * s / T)) := by ring
  rw [e, abs_mul, abs_neg, abs_of_nonneg (by have := pi_pos; positivity)]
  calc (H - m) * (π / T) * |2 * cos (π * s / T) * sin (π * s / T)| ≤ (H - m) * (π / T) * 1 := by
        gcongr
    _ = π * (H - m) / T := by ring

/-- `k η²/(2C) = k³ r²/(128 C U²)` at `η = k r/(8U)`. -/
theorem regional_constant {k C U r : ℝ} (hC : C ≠ 0) (hU : U ≠ 0) :
    k * (k * r / (8 * U)) ^ 2 / (2 * C) = k ^ 3 * r ^ 2 / (128 * C * U ^ 2) := by
  field_simp; ring

/-! ### The QA2R appendix -/

/-- The radial profile of the mollifier `315(1 − R²)³/(64π)` has unit mass in three
dimensions. -/
theorem mollifier_mass :
    ∫ R in (0 : ℝ)..1, 4 * π * R ^ 2 * (315 * (1 - R ^ 2) ^ 3 / (64 * π)) = 1 := by
  have e : (fun R : ℝ => 4 * π * R ^ 2 * (315 * (1 - R ^ 2) ^ 3 / (64 * π))) =
      fun R => 315 / 16 * (R ^ 2 - 3 * R ^ 4 + 3 * R ^ 6 - R ^ 8) := by
    funext R; field_simp; ring
  rw [e, integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => 315 / 16 *
    (x ^ 3 / 3 - 3 * x ^ 5 / 5 + 3 * x ^ 7 / 7 - x ^ 9 / 9)) (fun x _ => ?_)
    ((by fun_prop : Continuous fun R : ℝ => 315 / 16 *
      (R ^ 2 - 3 * R ^ 4 + 3 * R ^ 6 - R ^ 8)).intervalIntegrable _ _)]
  · norm_num
  · have := (((((hasDerivAt_pow 3 x).div_const 3).sub
      (((hasDerivAt_pow 5 x).const_mul 3).div_const 5)).add
      (((hasDerivAt_pow 7 x).const_mul 3).div_const 7)).sub
      ((hasDerivAt_pow 9 x).div_const 9)).const_mul (315 / 16 : ℝ)
    exact this.congr_deriv (by push_cast; ring)

/-- `D = ∫|∇g| ≤ 5/η`: the radial moment of `|φ′| = 315 · 6R(1 − R²)²/(64π)` is at most `5`. -/
theorem mollifier_D :
    ∫ R in (0 : ℝ)..1, 4 * π * R ^ 2 * (315 * (6 * R * (1 - R ^ 2) ^ 2) / (64 * π)) ≤ 5 := by
  have e : (fun R : ℝ => 4 * π * R ^ 2 * (315 * (6 * R * (1 - R ^ 2) ^ 2) / (64 * π))) =
      fun R => 945 / 8 * (R ^ 3 - 2 * R ^ 5 + R ^ 7) := by
    funext R; field_simp; ring
  rw [e, integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => 945 / 8 *
    (x ^ 4 / 4 - 2 * x ^ 6 / 6 + x ^ 8 / 8)) (fun x _ => ?_)
    ((by fun_prop : Continuous fun R : ℝ => 945 / 8 *
      (R ^ 3 - 2 * R ^ 5 + R ^ 7)).intervalIntegrable _ _)]
  · norm_num
  · have := ((((hasDerivAt_pow 4 x).div_const 4).sub
      (((hasDerivAt_pow 6 x).const_mul 2).div_const 6)).add
      ((hasDerivAt_pow 8 x).div_const 8)).const_mul (945 / 8 : ℝ)
    exact this.congr_deriv (by push_cast; ring)

/-- `H = ∫‖D²g‖ ≤ 36/η²`: the radial moment of `315[6(1 − R²)² + 24R²(1 − R²)]/(64π)` is at
most `36`. -/
theorem mollifier_H :
    ∫ R in (0 : ℝ)..1, 4 * π * R ^ 2 *
      (315 * (6 * (1 - R ^ 2) ^ 2 + 24 * R ^ 2 * (1 - R ^ 2)) / (64 * π)) ≤ 36 := by
  have e : (fun R : ℝ => 4 * π * R ^ 2 *
      (315 * (6 * (1 - R ^ 2) ^ 2 + 24 * R ^ 2 * (1 - R ^ 2)) / (64 * π))) =
      fun R => 315 / 16 * (6 * R ^ 2 + 12 * R ^ 4 - 18 * R ^ 6) := by
    funext R; field_simp; ring
  rw [e, integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => 315 / 16 *
    (6 * x ^ 3 / 3 + 12 * x ^ 5 / 5 - 18 * x ^ 7 / 7)) (fun x _ => ?_)
    ((by fun_prop : Continuous fun R : ℝ => 315 / 16 *
      (6 * R ^ 2 + 12 * R ^ 4 - 18 * R ^ 6)).intervalIntegrable _ _)]
  · norm_num
  · have := (((((hasDerivAt_pow 3 x).const_mul 6).div_const 3).add
      (((hasDerivAt_pow 5 x).const_mul 12).div_const 5)).sub
      (((hasDerivAt_pow 7 x).const_mul 18).div_const 7)).const_mul (315 / 16 : ℝ)
    exact this.congr_deriv (by push_cast; ring)

/-- From `0.008 ≤ 2(1.1)²δ + 2.6(δ + |∇ψ|)` and `δ < 10⁻⁴`: `|∇ψ| ≥ 0.0028`. -/
theorem grad_psi_lower {δ g : ℝ} (hδ : δ < 1e-4)
    (h : 0.008 ≤ 2 * 1.1 ^ 2 * δ + 2.6 * (δ + g)) : 0.0028 ≤ g := by
  nlinarith

/-- The freezing terms: `δ + 4r + 12(300δ/η² + 820η) ≤ 3601δ/η² + 0.00006` for
`η = r/8192`, `0 < r ≤ 10⁻⁵`. -/
theorem freeze_bound {δ r : ℝ} (hδ : 0 ≤ δ) (hr : 0 < r) (hr1 : r ≤ 1e-5) :
    δ + 4 * r + 12 * (300 * δ / (r / 8192) ^ 2 + 820 * (r / 8192)) ≤
      3601 * δ / (r / 8192) ^ 2 + 0.00006 := by
  have hη : 0 < r / 8192 := by positivity
  have hη1 : (r / 8192) ^ 2 ≤ 1 := by
    have : r / 8192 ≤ 1 := by linarith
    nlinarith
  have hδη : δ ≤ δ / (r / 8192) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have e : 12 * (300 * δ / (r / 8192) ^ 2) = 3600 * δ / (r / 8192) ^ 2 := by ring
  have e2 : 3601 * δ / (r / 8192) ^ 2 = δ / (r / 8192) ^ 2 + 3600 * δ / (r / 8192) ^ 2 := by
    ring
  nlinarith

/-- **The QA2R bound** `δ ≥ 5 · 10⁻¹⁵ r²`. Either `δ ≥ 10⁻⁴`, or the gradient bound
`3601δ/η² + 0.00006` along the unit-gradient curve of length `r/2` dominates the mollified
increase `0.0028 r/2 − 4.6η ≥ 0.0014 r/2`. -/
theorem qa2r_bound {δ r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1e-5)
    (hcurve : δ < 1e-4 → 0.0028 * r / 2 - 4.6 * (r / 8192) ≤
      (3601 * δ / (r / 8192) ^ 2 + 0.00006) * (r / 2)) :
    5e-15 * r ^ 2 ≤ δ := by
  by_cases hbig : 1e-4 ≤ δ
  · have : r ^ 2 ≤ 1e-10 := by nlinarith
    nlinarith
  · push Not at hbig
    have h := hcurve hbig
    have hinc : 0.0014 * r / 2 ≤ 0.0028 * r / 2 - 4.6 * (r / 8192) := by nlinarith
    have hη : 0 < (r / 8192) ^ 2 := by positivity
    have h2 : 0.0014 ≤ 3601 * δ / (r / 8192) ^ 2 + 0.00006 := by
      have := hinc.trans h
      nlinarith
    have h3 : 0.00134 * (r / 8192) ^ 2 ≤ 3601 * δ := by
      have : 0.00134 ≤ 3601 * δ / (r / 8192) ^ 2 := by linarith
      rwa [le_div_iff₀ hη] at this
    nlinarith

end PlasmaLean.Kinetic.WellIdentities
