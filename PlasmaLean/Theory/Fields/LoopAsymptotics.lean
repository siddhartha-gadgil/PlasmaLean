/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.CircularLoopQS
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The flux of the circular loop near the wire (paper, Example [loop])

Near the wire, `R = a + ρ cos θ`, `z = z₀ + ρ sin θ`, the flux `P = ⟪A, K⟫` of the circular loop
satisfies, uniformly in `θ` and `φ`,
`P = (μ₀ I a / 2π) log (a / ρ) + O(1)` (`loopFlux_asymptotic`) and
`∂P/∂ρ = −μ₀ I a / (2πρ) + O(1 + |log (ρ / a)|)` (`loopFlux_deriv_asymptotic`).

With `q = aR`, the integrand of `loopFlux_cyl` is `cos t / √D` with `D = ρ² + 2q(1 − cos t)`.
It is compared on `[−π, π]` with `1 / √(ρ² + q t²)` and `1 / (ρ² + q t²)^{3/2}`, whose integrals
are explicit (`integral_inv_sqrt`, `integral_inv_mul_sqrt`); the differences are bounded using
`(2/π²) t² ≤ 1 − cos t ≤ t² / 2` and `t² / 2 − (1 − cos t) ≤ t⁴ / 2`.
-/

open scoped RealInnerProductSpace
open Set MeasureTheory Filter Real Topology Metric

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.Loop

open PlasmaLean.Geometry PlasmaLean.Contract

/-! ## Elementary bounds -/

theorem one_sub_cos_eq (t : ℝ) : 1 - cos t = 2 * sin (t / 2) ^ 2 := by
  have h1 := cos_sq_add_sin_sq (t / 2)
  have h2 : cos t = cos (2 * (t / 2)) := by ring_nf
  rw [h2, cos_two_mul]
  linarith

theorem one_sub_cos_le (t : ℝ) : 1 - cos t ≤ t ^ 2 / 2 := by
  linarith [one_sub_sq_div_two_le_cos (x := t)]

theorem one_sub_cos_nonneg (t : ℝ) : 0 ≤ 1 - cos t := by linarith [cos_le_one t]

theorem le_one_sub_cos {t : ℝ} (ht : |t| ≤ π) : 2 / π ^ 2 * t ^ 2 ≤ 1 - cos t := by
  rw [one_sub_cos_eq]
  have hpi := pi_pos
  have key : ∀ s : ℝ, 0 ≤ s → s ≤ π → 2 / π ^ 2 * s ^ 2 ≤ 2 * sin (s / 2) ^ 2 := by
    intro s hs hsπ
    have h := mul_le_sin (x := s / 2) (by linarith) (by linarith)
    have h0 : 0 ≤ 2 / π * (s / 2) := by positivity
    have h2 : (2 / π * (s / 2)) ^ 2 ≤ sin (s / 2) ^ 2 := pow_le_pow_left₀ h0 h 2
    have : 2 / π ^ 2 * s ^ 2 = 2 * (2 / π * (s / 2)) ^ 2 := by field_simp
    rw [this]
    linarith
  rcases le_or_gt 0 t with h | h
  · exact key t h (by rwa [abs_of_nonneg h] at ht)
  · have := key (-t) (by linarith) (by rwa [abs_of_neg h] at ht)
    rwa [neg_div, sin_neg, neg_sq, neg_sq] at this

theorem sq_div_two_sub_le (t : ℝ) : t ^ 2 / 2 - (1 - cos t) ≤ t ^ 4 / 2 := by
  rcases le_or_gt |t| 1 with h | h
  · have hb := cos_bound h
    have h4 : |t| ^ 4 = t ^ 4 := by rw [pow_abs, abs_of_nonneg (by positivity)]
    rw [h4] at hb
    have := (abs_le.mp hb).2
    nlinarith [sq_nonneg (t ^ 2)]
  · have h1 : 1 ≤ t ^ 2 := by
      have := one_lt_sq_iff_one_lt_abs t |>.mpr h
      linarith
    nlinarith [one_sub_cos_nonneg t]

/-! ## Two explicit integrals -/

section Explicit

variable {ρ q : ℝ}

theorem sqrt_add_pos (hρ : 0 < ρ) (hq : 0 < q) (t : ℝ) : 0 < √q * t + √(ρ ^ 2 + q * t ^ 2) := by
  have h1 : |√q * t| < √(ρ ^ 2 + q * t ^ 2) := by
    rw [← sqrt_sq_eq_abs, mul_pow, sq_sqrt hq.le]
    exact sqrt_lt_sqrt (by positivity) (by nlinarith)
  linarith [neg_abs_le (√q * t)]

theorem hasDerivAt_log_sqrt (hρ : 0 < ρ) (hq : 0 < q) (t : ℝ) :
    HasDerivAt (fun t => log (√q * t + √(ρ ^ 2 + q * t ^ 2)) / √q)
      (1 / √(ρ ^ 2 + q * t ^ 2)) t := by
  have hS : 0 < ρ ^ 2 + q * t ^ 2 := by positivity
  have hsq : 0 < √q := sqrt_pos.mpr hq
  have h1 : HasDerivAt (fun t => ρ ^ 2 + q * t ^ 2) (q * (2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul q).const_add (ρ ^ 2)
  have h2 := h1.sqrt hS.ne'
  have h3 := ((hasDerivAt_id t).const_mul √q).add h2
  have h4 : HasDerivAt (fun t => log (√q * t + √(ρ ^ 2 + q * t ^ 2)) / √q)
      ((√q * 1 + q * (2 * t) / (2 * √(ρ ^ 2 + q * t ^ 2))) /
        (√q * t + √(ρ ^ 2 + q * t ^ 2)) / √q) t :=
    (h3.log (sqrt_add_pos hρ hq t).ne').div_const √q
  refine h4.congr_deriv ?_
  have hs : 0 < √(ρ ^ 2 + q * t ^ 2) := sqrt_pos.mpr hS
  have hpos := sqrt_add_pos hρ hq t
  have hq' : √q * √q = q := mul_self_sqrt hq.le
  field_simp
  linear_combination (-t) * hq'

/-- `∫_{−π}^{π} dt / √(ρ² + q t²) = (2 / √q) (log (√q π + √(ρ² + q π²)) − log ρ)`. -/
theorem integral_inv_sqrt (hρ : 0 < ρ) (hq : 0 < q) :
    ∫ t in (-π)..π, 1 / √(ρ ^ 2 + q * t ^ 2) =
      2 / √q * (log (√q * π + √(ρ ^ 2 + q * π ^ 2)) - log ρ) := by
  have hcont : Continuous fun t : ℝ => 1 / √(ρ ^ 2 + q * t ^ 2) := by
    refine continuous_const.div (by fun_prop) fun t => (sqrt_pos.mpr (by positivity)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_log_sqrt hρ hq t)
    (hcont.intervalIntegrable _ _)]
  have hS : 0 < ρ ^ 2 + q * π ^ 2 := by positivity
  set S := √(ρ ^ 2 + q * π ^ 2)
  have hprod : (√q * -π + √(ρ ^ 2 + q * (-π) ^ 2)) * (√q * π + S) = ρ ^ 2 := by
    rw [neg_sq]
    have h1 : S ^ 2 = ρ ^ 2 + q * π ^ 2 := sq_sqrt hS.le
    have h2 : √q ^ 2 = q := sq_sqrt hq.le
    nlinarith [h1, h2]
  have hpos1 := sqrt_add_pos hρ hq π
  have hpos2 := sqrt_add_pos hρ hq (-π)
  have hlog : log (√q * -π + √(ρ ^ 2 + q * (-π) ^ 2)) = 2 * log ρ - log (√q * π + S) := by
    have := congrArg log hprod
    rw [log_mul hpos2.ne' hpos1.ne', log_pow] at this
    push_cast at this
    linarith
  rw [hlog]
  ring

theorem hasDerivAt_div_sqrt (hρ : 0 < ρ) (hq : 0 < q) (t : ℝ) :
    HasDerivAt (fun t => t / (ρ ^ 2 * √(ρ ^ 2 + q * t ^ 2)))
      (1 / ((ρ ^ 2 + q * t ^ 2) * √(ρ ^ 2 + q * t ^ 2))) t := by
  have hS : 0 < ρ ^ 2 + q * t ^ 2 := by positivity
  have hs : 0 < √(ρ ^ 2 + q * t ^ 2) := sqrt_pos.mpr hS
  have h1 : HasDerivAt (fun t => ρ ^ 2 + q * t ^ 2) (q * (2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul q).const_add (ρ ^ 2)
  have h2 := (h1.sqrt hS.ne').const_mul (ρ ^ 2)
  have h3 : HasDerivAt (fun t => t / (ρ ^ 2 * √(ρ ^ 2 + q * t ^ 2)))
      ((1 * (ρ ^ 2 * √(ρ ^ 2 + q * t ^ 2)) -
        t * (ρ ^ 2 * (q * (2 * t) / (2 * √(ρ ^ 2 + q * t ^ 2))))) /
        (ρ ^ 2 * √(ρ ^ 2 + q * t ^ 2)) ^ 2) t :=
    (hasDerivAt_id t).div h2 (by positivity)
  refine h3.congr_deriv ?_
  have hsq : √(ρ ^ 2 + q * t ^ 2) ^ 2 = ρ ^ 2 + q * t ^ 2 := sq_sqrt hS.le
  field_simp
  nlinarith [hsq]

/-- `∫_{−π}^{π} dt / (ρ² + q t²)^{3/2} = 2π / (ρ² √(ρ² + q π²))`. -/
theorem integral_inv_mul_sqrt (hρ : 0 < ρ) (hq : 0 < q) :
    ∫ t in (-π)..π, 1 / ((ρ ^ 2 + q * t ^ 2) * √(ρ ^ 2 + q * t ^ 2)) =
      2 * π / (ρ ^ 2 * √(ρ ^ 2 + q * π ^ 2)) := by
  have hcont : Continuous fun t : ℝ => 1 / ((ρ ^ 2 + q * t ^ 2) * √(ρ ^ 2 + q * t ^ 2)) := by
    refine continuous_const.div (by fun_prop) fun t => ?_
    have : 0 < ρ ^ 2 + q * t ^ 2 := by positivity
    exact (mul_pos this (sqrt_pos.mpr this)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_div_sqrt hρ hq t)
    (hcont.intervalIntegrable _ _), neg_sq]
  ring

end Explicit

/-! ## Pointwise comparison -/

section Compare

variable {ρ q t : ℝ}

/-- The basic inequalities for `D = ρ² + 2q(1 − cos t)` and `B = ρ² + q t²` on `[−π, π]`. -/
theorem compare_facts (hq : 0 < q) (ht : |t| ≤ π) :
    ρ ^ 2 ≤ ρ ^ 2 + 2 * q * (1 - cos t) ∧
    ρ ^ 2 + 4 * q / π ^ 2 * t ^ 2 ≤ ρ ^ 2 + 2 * q * (1 - cos t) ∧
    ρ ^ 2 + 2 * q * (1 - cos t) ≤ ρ ^ 2 + q * t ^ 2 ∧
    (ρ ^ 2 + q * t ^ 2) - (ρ ^ 2 + 2 * q * (1 - cos t)) ≤ q * t ^ 4 := by
  have h1 := one_sub_cos_nonneg t
  have h2 := le_one_sub_cos ht
  have h3 := one_sub_cos_le t
  have h4 := sq_div_two_sub_le t
  have hpi : 0 < π ^ 2 := by positivity
  refine ⟨by nlinarith, ?_, by nlinarith, by nlinarith⟩
  have : 4 * q / π ^ 2 * t ^ 2 = 2 * q * (2 / π ^ 2 * t ^ 2) := by field_simp; ring
  rw [this]
  nlinarith

theorem sqrt_lower (hq : 0 < q) {D : ℝ} (hD : ρ ^ 2 + 4 * q / π ^ 2 * t ^ 2 ≤ D) :
    2 * √q / π * |t| ≤ √D := by
  rw [show 2 * √q / π * |t| = √((2 * √q / π * |t|) ^ 2) from
    (sqrt_sq (by positivity)).symm]
  apply sqrt_le_sqrt
  rw [mul_pow, div_pow, mul_pow, sq_sqrt hq.le, sq_abs]
  nlinarith [sq_nonneg ρ]

/-- `|cos t / √D − 1 / √B| ≤ (1 + π² / 2) / √q`. -/
theorem abs_sub_inv_sqrt_le (hρ : 0 < ρ) (hq : 0 < q) (ht : |t| ≤ π) :
    |cos t / √(ρ ^ 2 + 2 * q * (1 - cos t)) - 1 / √(ρ ^ 2 + q * t ^ 2)| ≤
      (1 + π ^ 2 / 2) / √q := by
  obtain ⟨hD0, hDc, hDB, hBD⟩ := compare_facts (ρ := ρ) hq ht
  set D := ρ ^ 2 + 2 * q * (1 - cos t) with hDdef
  set B := ρ ^ 2 + q * t ^ 2
  have hDpos : 0 < D := lt_of_lt_of_le (by positivity) hD0
  have hBpos : 0 < B := hDpos.trans_le hDB
  set sD := √D
  set sB := √B
  have hsD : 0 < sD := sqrt_pos.mpr hDpos
  have hsB : 0 < sB := sqrt_pos.mpr hBpos
  have hsD2 : sD ^ 2 = D := sq_sqrt hDpos.le
  have hsB2 : sB ^ 2 = B := sq_sqrt hBpos.le
  have hsq : 0 < √q := sqrt_pos.mpr hq
  have hsq2 : √q ^ 2 = q := sq_sqrt hq.le
  have hc := one_sub_cos_nonneg t
  have hc2 : 1 - cos t ≤ 2 := by linarith [neg_one_le_cos t]
  have hsDB : sD ≤ sB := sqrt_le_sqrt hDB
  have hlow := sqrt_lower (ρ := ρ) hq hDc
  -- the two pieces
  have hA : (1 - cos t) / sD ≤ 1 / √q := by
    rw [div_le_div_iff₀ hsD hsq]
    have hsq' : (1 - cos t) * √q ≤ sD := by
      rw [← pow_le_pow_iff_left₀ (by positivity) hsD.le two_ne_zero, mul_pow, hsq2, hsD2,
        hDdef]
      nlinarith [sq_nonneg ρ]
    linarith
  have hB1 : 0 ≤ 1 / sD - 1 / sB := by
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le hsD hsDB
  have hB2 : 1 / sD - 1 / sB ≤ π * |t| / (2 * √q) := by
    have step : 1 / sD - 1 / sB ≤ (B - D) / (sD * B) := by
      rw [div_sub_div _ _ hsD.ne' hsB.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      rw [← hsB2, ← hsD2]
      nlinarith [mul_nonneg (sub_nonneg.mpr hsDB) (mul_pos (mul_pos hsD hsD) hsB).le]
    refine step.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hBq : q * t ^ 2 ≤ B := by nlinarith [sq_nonneg ρ]
    have ht4 : t ^ 4 = |t| ^ 2 * |t| ^ 2 := by rw [sq_abs]; ring
    have hlow' : 2 * √q * |t| ≤ π * sD := by
      have := hlow
      rw [div_mul_eq_mul_div, div_le_iff₀ pi_pos] at this
      linarith
    have habs : 0 ≤ |t| := abs_nonneg t
    calc (B - D) * (2 * √q) ≤ q * t ^ 4 * (2 * √q) := by nlinarith
      _ = (2 * √q * |t|) * |t| * (q * |t| ^ 2) := by rw [ht4]; ring
      _ ≤ (π * sD) * |t| * (q * |t| ^ 2) := by gcongr
      _ = π * |t| * (sD * (q * t ^ 2)) := by rw [sq_abs]; ring
      _ ≤ π * |t| * (sD * B) := by gcongr
  have hsplit : cos t / sD - 1 / sB = -((1 - cos t) / sD) + (1 / sD - 1 / sB) := by ring
  rw [hsplit]
  have hA0 : 0 ≤ (1 - cos t) / sD := by positivity
  have hπt : π * |t| / (2 * √q) ≤ π ^ 2 / 2 / √q := by
    rw [div_le_div_iff₀ (by positivity) hsq]
    have := mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ π * √q)
    nlinarith [pi_pos]
  rw [abs_le, add_div]
  constructor <;> linarith

/-- `ρ |cos t / D^{3/2} − 1 / B^{3/2}| ≤ (1/2 + π⁴/8) / q`. -/
theorem abs_sub_inv_pow_le (hρ : 0 < ρ) (hq : 0 < q) (ht : |t| ≤ π) :
    ρ * |cos t / ((ρ ^ 2 + 2 * q * (1 - cos t)) * √(ρ ^ 2 + 2 * q * (1 - cos t))) -
      1 / ((ρ ^ 2 + q * t ^ 2) * √(ρ ^ 2 + q * t ^ 2))| ≤ (1 / 2 + π ^ 4 / 8) / q := by
  obtain ⟨hD0, hDc, hDB, hBD⟩ := compare_facts (ρ := ρ) hq ht
  set D := ρ ^ 2 + 2 * q * (1 - cos t) with hDdef
  set B := ρ ^ 2 + q * t ^ 2
  have hDpos : 0 < D := lt_of_lt_of_le (by positivity) hD0
  have hBpos : 0 < B := hDpos.trans_le hDB
  set sD := √D
  set sB := √B
  have hsD : 0 < sD := sqrt_pos.mpr hDpos
  have hsB : 0 < sB := sqrt_pos.mpr hBpos
  have hsD2 : sD ^ 2 = D := sq_sqrt hDpos.le
  have hsB2 : sB ^ 2 = B := sq_sqrt hBpos.le
  have hc := one_sub_cos_nonneg t
  have hsDB : sD ≤ sB := sqrt_le_sqrt hDB
  have hρsD : ρ ≤ sD := by
    rw [← pow_le_pow_iff_left₀ hρ.le hsD.le two_ne_zero, hsD2]; exact hD0
  have hpi4 : 0 < π ^ 4 := by positivity
  -- first piece
  have hA : ρ * ((1 - cos t) / (D * sD)) ≤ 1 / (2 * q) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : 2 * q * (1 - cos t) ≤ D := by rw [hDdef]; nlinarith [sq_nonneg ρ]
    nlinarith [mul_le_mul h2 hρsD hρ.le hDpos.le, hc]
  -- second piece
  have hB1 : 0 ≤ 1 / (D * sD) - 1 / (B * sB) := by
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul hDB hsDB hsD.le hBpos.le)
  have hB2 : 1 / (D * sD) - 1 / (B * sB) ≤ 2 * (B - D) / (D ^ 2 * sD) := by
    rw [div_sub_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    rw [← hsB2, ← hsD2]
    have hd : 0 ≤ sB - sD := sub_nonneg.mpr hsDB
    nlinarith [mul_nonneg hd (mul_pos (mul_pos hsD hsD) hsB).le,
      mul_nonneg (mul_nonneg hd hd) (mul_pos (mul_pos (mul_pos hsD hsD) hsB) hsD).le,
      mul_nonneg hd (mul_pos (mul_pos (pow_pos hsD 4) hsB) hsB).le,
      mul_nonneg hd (mul_pos (mul_pos (pow_pos hsD 3) hsB) (mul_pos hsB hsB)).le,
      mul_nonneg hd (mul_pos (pow_pos hsD 5) hsB).le]
  have hB3 : ρ * (2 * (B - D) / (D ^ 2 * sD)) ≤ π ^ 4 / (8 * q) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have hct : 4 * q / π ^ 2 * t ^ 2 ≤ D := by nlinarith [sq_nonneg ρ]
    have hct0 : 0 ≤ 4 * q / π ^ 2 * t ^ 2 := by positivity
    have hD2 : (4 * q / π ^ 2 * t ^ 2) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hct0 hct 2
    have hexp : π ^ 4 * (4 * q / π ^ 2 * t ^ 2) ^ 2 = 16 * q ^ 2 * t ^ 4 := by
      field_simp; ring
    have hBD0 : 0 ≤ B - D := sub_nonneg.mpr hDB
    calc ρ * (2 * (B - D)) * (8 * q) ≤ ρ * (2 * (q * t ^ 4)) * (8 * q) := by gcongr
      _ = (π ^ 4 * (4 * q / π ^ 2 * t ^ 2) ^ 2) * ρ := by rw [hexp]; ring
      _ ≤ (π ^ 4 * D ^ 2) * sD := by gcongr
      _ = π ^ 4 * (D ^ 2 * sD) := by ring
  have hsplit : cos t / (D * sD) - 1 / (B * sB) =
      -((1 - cos t) / (D * sD)) + (1 / (D * sD) - 1 / (B * sB)) := by ring
  rw [hsplit]
  have hA0 : 0 ≤ (1 - cos t) / (D * sD) := by positivity
  have hfin : (1 / 2 + π ^ 4 / 8) / q = 1 / (2 * q) + π ^ 4 / (8 * q) := by
    field_simp
  rw [hfin]
  have e1 := mul_le_mul_of_nonneg_left hB2 hρ.le
  have e2 := mul_nonneg hρ.le hA0
  have e3 := mul_nonneg hρ.le hB1
  rw [← abs_of_pos hρ, ← abs_mul, abs_le]
  constructor <;> linarith

/-- `(1 − cos t) / D^{3/2} ≤ 1 / (2q √(ρ² + (4q/π²) t²))`. -/
theorem one_sub_cos_div_le (hρ : 0 < ρ) (hq : 0 < q) (ht : |t| ≤ π) :
    (1 - cos t) / ((ρ ^ 2 + 2 * q * (1 - cos t)) * √(ρ ^ 2 + 2 * q * (1 - cos t))) ≤
      1 / (2 * q) * (1 / √(ρ ^ 2 + 4 * q / π ^ 2 * t ^ 2)) := by
  obtain ⟨hD0, hDc, -, -⟩ := compare_facts (ρ := ρ) hq ht
  set D := ρ ^ 2 + 2 * q * (1 - cos t) with hDdef
  have hDpos : 0 < D := lt_of_lt_of_le (by positivity) hD0
  have hE : 0 < ρ ^ 2 + 4 * q / π ^ 2 * t ^ 2 := by positivity
  have hsD : 0 < √D := sqrt_pos.mpr hDpos
  have hsE : 0 < √(ρ ^ 2 + 4 * q / π ^ 2 * t ^ 2) := sqrt_pos.mpr hE
  have hle : √(ρ ^ 2 + 4 * q / π ^ 2 * t ^ 2) ≤ √D := sqrt_le_sqrt hDc
  have hc := one_sub_cos_nonneg t
  have h2 : 2 * q * (1 - cos t) ≤ D := by rw [hDdef]; nlinarith [sq_nonneg ρ]
  rw [one_div_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul h2 hle hsE.le hDpos.le]

/-- `1 / √D ≤ 1 / √(ρ² + (4q/π²) t²)`. -/
theorem inv_sqrt_le (hρ : 0 < ρ) (hq : 0 < q) (ht : |t| ≤ π) :
    1 / √(ρ ^ 2 + 2 * q * (1 - cos t)) ≤ 1 / √(ρ ^ 2 + 4 * q / π ^ 2 * t ^ 2) := by
  obtain ⟨-, hDc, -, -⟩ := compare_facts (ρ := ρ) hq ht
  exact one_div_le_one_div_of_le (sqrt_pos.mpr (by positivity)) (sqrt_le_sqrt hDc)
end Compare

/-! ## The flux near the wire -/

section Wire

variable {μ₀ I a z₀ : ℝ}

/-- `D = ρ² + 2aR(1 − cos t)` with `R = a + ρ cos θ`. -/
def Dfun (a θ r t : ℝ) : ℝ := r ^ 2 + 2 * (a * (a + r * cos θ)) * (1 - cos t)

/-- `J(ρ) = ∫_{−π}^{π} cos t / √D dt`. -/
def Jint (a θ r : ℝ) : ℝ := ∫ t in (-π)..π, cos t / √(Dfun a θ r t)

theorem norm_cylPoint_sub (R φ z t : ℝ) :
    ‖cylPoint R φ z - circularCoil a z₀ t‖ =
      √(R ^ 2 + a ^ 2 + (z - z₀) ^ 2 - 2 * a * R * cos (t - φ)) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp [Fin.sum_univ_three, cylPoint, circularCoil, cos_sub]
  linear_combination R ^ 2 * sin_sq_add_cos_sq φ + a ^ 2 * sin_sq_add_cos_sq t

theorem wire_identity (a θ r s : ℝ) :
    (a + r * cos θ) ^ 2 + a ^ 2 + (z₀ + r * sin θ - z₀) ^ 2 - 2 * a * (a + r * cos θ) * cos s =
      Dfun a θ r s := by
  simp only [Dfun]
  linear_combination r ^ 2 * sin_sq_add_cos_sq θ

theorem Dfun_pos {a θ r : ℝ} (ha : 0 < a) (hr : 0 < r) (hra : r < a) (t : ℝ) :
    0 < Dfun a θ r t := by
  have hR : 0 < a + r * cos θ := by nlinarith [neg_one_le_cos θ]
  have := one_sub_cos_nonneg t
  simp only [Dfun]
  positivity

theorem offWire_near {θ r φ : ℝ} (ha : 0 < a) (hr : 0 < r) (hra : r < a) :
    OffWire a z₀ (cylPoint (a + r * cos θ) φ (z₀ + r * sin θ)) := by
  intro t h
  have hn := norm_cylPoint_sub (a := a) (z₀ := z₀) (a + r * cos θ) φ (z₀ + r * sin θ) t
  rw [h, norm_zero, wire_identity] at hn
  exact (sqrt_pos.mpr (Dfun_pos ha hr hra (t - φ))).ne' hn.symm

/-- **The flux near the wire**: `P = (μ₀ I a R / 4π) J(ρ)`. -/
theorem loopFlux_near {θ r φ : ℝ} (ha : 0 < a) (hr : 0 < r) (hra : r < a) :
    loopFlux μ₀ I a z₀ (cylPoint (a + r * cos θ) φ (z₀ + r * sin θ)) =
      μ₀ * I * a * (a + r * cos θ) / (4 * π) * Jint a θ r := by
  rw [loopFlux_cyl (offWire_near ha hr hra), Jint]
  congr 1
  simp only [wire_identity]
  have hper : Function.Periodic (fun t => cos t / √(Dfun a θ r t)) (2 * π) := fun t => by
    simp only [Dfun, cos_add_two_pi]
  have := hper.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add] at this
  exact this.symm

end Wire

/-! ## Bounds on the explicit terms -/

section Terms

variable {a r κ β : ℝ}

/-- `|log (√κ π + √(r² + κ π²))| ≤ |log a| + |log (2β)|` when `a² ≤ κ π² ≤ (β a)² − r²`. -/
theorem abs_log_sum_le (ha : 0 < a) (hκ : 0 < κ) (hlo : a ^ 2 ≤ κ * π ^ 2)
    (hhi : r ^ 2 + κ * π ^ 2 ≤ (β * a) ^ 2) (hβ : 0 < β) :
    |log (√κ * π + √(r ^ 2 + κ * π ^ 2))| ≤ |log a| + |log (2 * β)| := by
  have hk : √κ * π = √(κ * π ^ 2) := by rw [sqrt_mul hκ.le, sqrt_sq pi_pos.le]
  have h1 : a ≤ √κ * π := by
    rw [hk, ← sqrt_sq ha.le]
    exact sqrt_le_sqrt hlo
  have h2 : √κ * π ≤ √(r ^ 2 + κ * π ^ 2) := by
    rw [hk]
    exact sqrt_le_sqrt (by nlinarith [sq_nonneg r])
  have h3 : √(r ^ 2 + κ * π ^ 2) ≤ β * a := by
    rw [← sqrt_sq (by positivity : 0 ≤ β * a)]
    exact sqrt_le_sqrt hhi
  have hx : 0 < √κ * π + √(r ^ 2 + κ * π ^ 2) := by linarith
  have hlo' : log a ≤ log (√κ * π + √(r ^ 2 + κ * π ^ 2)) :=
    log_le_log ha (by linarith [sqrt_nonneg (r ^ 2 + κ * π ^ 2)])
  have hhi' : log (√κ * π + √(r ^ 2 + κ * π ^ 2)) ≤ log (2 * β) + log a := by
    rw [← log_mul (by positivity) ha.ne']
    exact log_le_log hx (by linarith)
  rw [abs_le]
  constructor <;> linarith [abs_nonneg (log a), neg_abs_le (log a), le_abs_self (log a),
    neg_abs_le (log (2 * β)), le_abs_self (log (2 * β))]

/-- `r |log r| ≤ 1 + a²` for `0 < r ≤ a`. -/
theorem mul_abs_log_le (hr : 0 < r) (hra : r ≤ a) : r * |log r| ≤ 1 + a ^ 2 := by
  rcases le_or_gt r 1 with h | h
  · have := abs_log_mul_self_lt r hr h
    rw [abs_mul, abs_of_pos hr] at this
    nlinarith [sq_nonneg a]
  · rw [abs_of_nonneg (log_nonneg h.le)]
    have := log_le_sub_one_of_pos hr
    nlinarith

end Terms

/-! ## The flux: `P = (μ₀ I a / 2π) log (a / ρ) + O(1)` -/

section Value

variable {a θ r : ℝ}

theorem q_bounds (ha : 0 < a) (hr : 0 < r) (hra : r ≤ a / 2) :
    a ^ 2 / 2 ≤ a * (a + r * cos θ) ∧ a * (a + r * cos θ) ≤ 3 * a ^ 2 / 2 ∧
      |a * (a + r * cos θ) - a ^ 2| ≤ a * r := by
  have h1 := neg_one_le_cos θ
  have h2 := cos_le_one θ
  have har : 0 < a * r := by positivity
  have h3 : -(a * r) ≤ a * r * cos θ := by
    have := mul_le_mul_of_nonneg_left h1 har.le; linarith
  have h4 : a * r * cos θ ≤ a * r := by
    have := mul_le_mul_of_nonneg_left h2 har.le; linarith
  have e : a * (a + r * cos θ) = a ^ 2 + a * r * cos θ := by ring
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  rw [show a * (a + r * cos θ) - a ^ 2 = a * r * cos θ by ring, abs_mul, abs_of_pos har]
  exact mul_le_of_le_one_right har.le (abs_cos_le_one θ)

theorem sqrt_q_bounds (ha : 0 < a) (hr : 0 < r) (hra : r ≤ a / 2) :
    √(a * (a + r * cos θ)) ≤ 2 * a ∧ |√(a * (a + r * cos θ)) - a| ≤ r := by
  obtain ⟨hq1, hq2, hq3⟩ := q_bounds (θ := θ) ha hr hra
  have hq : 0 < a * (a + r * cos θ) := by nlinarith
  set q := a * (a + r * cos θ)
  have hsq : 0 < √q := sqrt_pos.mpr hq
  have hsq2 : √q ^ 2 = q := sq_sqrt hq.le
  refine ⟨?_, ?_⟩
  · rw [← sqrt_sq (by positivity : 0 ≤ 2 * a)]
    exact sqrt_le_sqrt (by nlinarith)
  · have : |√q - a| * (√q + a) = |q - a ^ 2| := by
      rw [← abs_of_pos (by positivity : 0 < √q + a), ← abs_mul]
      congr 1
      linear_combination hsq2
    have h3 : |√q - a| * (√q + a) ≤ a * r := this ▸ hq3
    nlinarith [abs_nonneg (√q - a)]

/-- `|J(ρ) − (2/√q)(log (√q π + √(ρ² + q π²)) − log ρ)| ≤ 2π (1 + π²/2) / √q`. -/
theorem Jint_sub_le (ha : 0 < a) (hr : 0 < r) (hra : r ≤ a / 2) :
    |Jint a θ r - 2 / √(a * (a + r * cos θ)) * (log (√(a * (a + r * cos θ)) * π +
      √(r ^ 2 + a * (a + r * cos θ) * π ^ 2)) - log r)| ≤
      2 * π * ((1 + π ^ 2 / 2) / √(a * (a + r * cos θ))) := by
  obtain ⟨hq1, -, -⟩ := q_bounds (θ := θ) ha hr hra
  have hq : 0 < a * (a + r * cos θ) := by nlinarith
  rw [← integral_inv_sqrt hr hq, Jint]
  have hD : ∀ t, 0 < Dfun a θ r t := Dfun_pos ha hr (by linarith)
  have hc1 : Continuous fun t => cos t / √(Dfun a θ r t) := by
    refine continuous_cos.div (by unfold Dfun; fun_prop) fun t => (sqrt_pos.mpr (hD t)).ne'
  have hc2 : Continuous fun t : ℝ => 1 / √(r ^ 2 + a * (a + r * cos θ) * t ^ 2) :=
    continuous_const.div (by fun_prop) fun t => (sqrt_pos.mpr (by positivity)).ne'
  rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -π) (b := π)
    (C := (1 + π ^ 2 / 2) / √(a * (a + r * cos θ)))
    (f := fun t => cos t / √(Dfun a θ r t) - 1 / √(r ^ 2 + a * (a + r * cos θ) * t ^ 2))
    fun t ht => by
      rw [uIoc_of_le (by linarith [pi_pos])] at ht
      have htπ : |t| ≤ π := abs_le.mpr ⟨ht.1.le, ht.2⟩
      exact abs_sub_inv_sqrt_le hr hq htπ
  rw [Real.norm_eq_abs, show |π - -π| = 2 * π by rw [abs_of_pos (by linarith [pi_pos])]; ring]
    at this
  linarith

theorem R_div_sqrt_q (ha : 0 < a) (hq : 0 < a * (a + r * cos θ)) :
    (a + r * cos θ) * (2 / √(a * (a + r * cos θ))) = 2 * (√(a * (a + r * cos θ)) / a) := by
  have hsq : 0 < √(a * (a + r * cos θ)) := sqrt_pos.mpr hq
  have h2 := mul_self_sqrt hq.le
  field_simp
  linear_combination -h2

/-- **The flux near the wire** (paper, Example [loop]): uniformly in `θ` and `φ`,
`P = (μ₀ I a / 2π) log (a / ρ) + O(1)` as `ρ → 0`, where `R = a + ρ cos θ`, `z = z₀ + ρ sin θ`. -/
theorem loopFlux_asymptotic (ha : 0 < a) (μ₀ I z₀ : ℝ) : ∃ C, ∀ r, 0 < r → r ≤ a / 2 →
    ∀ θ φ, |loopFlux μ₀ I a z₀ (cylPoint (a + r * cos θ) φ (z₀ + r * sin θ)) -
      μ₀ * I * a / (2 * π) * log (a / r)| ≤ C := by
  set k := μ₀ * I * a / (4 * π)
  refine ⟨|k| * (4 * π * (1 + π ^ 2 / 2) +
    2 * (3 * |log a| + 2 * |log (2 * (2 * π))| + (1 + a ^ 2) / a)), fun r hr hra θ φ => ?_⟩
  obtain ⟨hq1, hq2, -⟩ := q_bounds (θ := θ) ha hr hra
  obtain ⟨hs1, hs2⟩ := sqrt_q_bounds (θ := θ) ha hr hra
  have hq : 0 < a * (a + r * cos θ) := by nlinarith
  have hJ := Jint_sub_le (θ := θ) ha hr hra
  rw [loopFlux_near ha hr (by linarith)]
  set q := a * (a + r * cos θ) with hqdef
  set R := a + r * cos θ
  have hR : 0 < R := by nlinarith
  have hsq : 0 < √q := sqrt_pos.mpr hq
  set L := log (√q * π + √(r ^ 2 + q * π ^ 2))
  set J := Jint a θ r
  have hL : |L| ≤ |log a| + |log (2 * (2 * π))| := by
    have hpi : 3 < π := pi_gt_three
    have hπ2 : 9 ≤ π ^ 2 := by nlinarith
    have hr2 : r ^ 2 ≤ a ^ 2 / 4 := by nlinarith
    refine abs_log_sum_le ha hq ?_ ?_ (by positivity)
    · nlinarith [mul_le_mul_of_nonneg_left hπ2 hq.le]
    · nlinarith [mul_le_mul_of_nonneg_right hq2 (sq_nonneg π), mul_le_mul_of_nonneg_left hπ2
        (sq_nonneg a)]
  have hRM := R_div_sqrt_q (θ := θ) (r := r) ha hq
  have hE : μ₀ * I * a * R / (4 * π) * J - μ₀ * I * a / (2 * π) * log (a / r) =
      k * R * (J - 2 / √q * (L - log r)) +
        2 * k * ((√q / a) * L - log a + (1 - √q / a) * log r) := by
    rw [log_div ha.ne' hr.ne', show μ₀ * I * a * R / (4 * π) = k * R by simp only [k]; ring,
      show μ₀ * I * a / (2 * π) = 2 * k by simp only [k]; ring]
    have : k * R * (2 / √q * (L - log r)) = 2 * k * (√q / a) * (L - log r) := by
      rw [show k * R * (2 / √q * (L - log r)) = k * (R * (2 / √q)) * (L - log r) by ring, hRM]
      ring
    linear_combination this
  rw [hE]
  -- the two pieces
  have hP1 : |k * R * (J - 2 / √q * (L - log r))| ≤ |k| * (4 * π * (1 + π ^ 2 / 2)) := by
    rw [abs_mul, abs_mul, abs_of_pos hR]
    have hRq : R / √q = √q / a := by
      rw [div_eq_div_iff hsq.ne' ha.ne']
      have := mul_self_sqrt hq.le
      rw [hqdef] at this
      linear_combination -this
    have h1 : R * ((1 + π ^ 2 / 2) / √q) = (1 + π ^ 2 / 2) * (√q / a) := by
      rw [← hRq]; ring
    have h2 : √q / a ≤ 2 := by rw [div_le_iff₀ ha]; linarith
    calc |k| * R * |J - 2 / √q * (L - log r)| ≤ |k| * R * (2 * π * ((1 + π ^ 2 / 2) / √q)) := by
          gcongr
      _ = |k| * (2 * π) * (R * ((1 + π ^ 2 / 2) / √q)) := by ring
      _ = |k| * (2 * π) * ((1 + π ^ 2 / 2) * (√q / a)) := by rw [h1]
      _ ≤ |k| * (2 * π) * ((1 + π ^ 2 / 2) * 2) := by gcongr
      _ = |k| * (4 * π * (1 + π ^ 2 / 2)) := by ring
  have hP2 : |(√q / a) * L - log a + (1 - √q / a) * log r| ≤
      3 * |log a| + 2 * |log (2 * (2 * π))| + (1 + a ^ 2) / a := by
    have h2 : √q / a ≤ 2 := by rw [div_le_iff₀ ha]; linarith
    have h0 : 0 ≤ √q / a := by positivity
    have h3 : |1 - √q / a| ≤ r / a := by
      rw [show 1 - √q / a = -((√q - a) / a) by field_simp; ring, abs_neg, abs_div,
        abs_of_pos ha]
      exact div_le_div_of_nonneg_right hs2 ha.le
    have h4 : |(1 - √q / a) * log r| ≤ (1 + a ^ 2) / a := by
      rw [abs_mul]
      calc |1 - √q / a| * |log r| ≤ r / a * |log r| := by gcongr
        _ = r * |log r| / a := by ring
        _ ≤ (1 + a ^ 2) / a := by
          gcongr
          exact mul_abs_log_le hr (by linarith)
    have h5 : |(√q / a) * L| ≤ 2 * (|log a| + |log (2 * (2 * π))|) := by
      rw [abs_mul, abs_of_nonneg h0]
      exact mul_le_mul h2 hL (abs_nonneg _) (by norm_num)
    calc |(√q / a) * L - log a + (1 - √q / a) * log r|
        ≤ |(√q / a) * L| + |log a| + |(1 - √q / a) * log r| := by
          have := abs_add_le ((√q / a) * L - log a) ((1 - √q / a) * log r)
          have := abs_sub ((√q / a) * L) (log a)
          linarith
      _ ≤ 3 * |log a| + 2 * |log (2 * (2 * π))| + (1 + a ^ 2) / a := by linarith
  calc |k * R * (J - 2 / √q * (L - log r)) +
        2 * k * ((√q / a) * L - log a + (1 - √q / a) * log r)|
      ≤ |k * R * (J - 2 / √q * (L - log r))| +
        |2 * k * ((√q / a) * L - log a + (1 - √q / a) * log r)| := abs_add_le _ _
    _ ≤ |k| * (4 * π * (1 + π ^ 2 / 2)) +
        2 * |k| * (3 * |log a| + 2 * |log (2 * (2 * π))| + (1 + a ^ 2) / a) := by
      rw [abs_mul (2 * k), abs_mul 2, abs_two]
      gcongr
    _ = _ := by ring

end Value

/-! ## Differentiating under the integral -/

section Deriv

variable {a θ r : ℝ}

/-- The `ρ`-derivative of the integrand `cos t / √D`. -/
def dF (a θ r t : ℝ) : ℝ :=
  -(cos t * (r + a * cos θ * (1 - cos t))) / (Dfun a θ r t * √(Dfun a θ r t))

theorem hasDerivAt_integrand (ha : 0 < a) (hr : 0 < r) (hra : r < a) (t : ℝ) :
    HasDerivAt (fun r => cos t / √(Dfun a θ r t)) (dF a θ r t) r := by
  have hD := Dfun_pos (θ := θ) ha hr hra t
  have h1 : HasDerivAt (fun r => Dfun a θ r t) (2 * r + 2 * a * cos θ * (1 - cos t)) r := by
    have := (hasDerivAt_pow 2 r).add (((((hasDerivAt_id r).mul_const (cos θ)).const_add a
      ).const_mul a).const_mul 2 |>.mul_const (1 - cos t))
    refine this.congr_deriv ?_
    ring
  have h2 := (hasDerivAt_const r (cos t)).div (h1.sqrt hD.ne') (sqrt_pos.mpr hD).ne'
  refine h2.congr_deriv ?_
  have hs : 0 < √(Dfun a θ r t) := sqrt_pos.mpr hD
  have hs2 : √(Dfun a θ r t) ^ 2 = Dfun a θ r t := sq_sqrt hD.le
  simp only [dF]
  field_simp
  rw [hs2]
  ring

theorem continuous_integrand (ha : 0 < a) (hr : 0 < r) (hra : r < a) :
    Continuous fun t => cos t / √(Dfun a θ r t) :=
  continuous_cos.div (by unfold Dfun; fun_prop) fun t =>
    (sqrt_pos.mpr (Dfun_pos ha hr hra t)).ne'

theorem continuous_dF (ha : 0 < a) (hr : 0 < r) (hra : r < a) :
    Continuous fun t => dF a θ r t := by
  unfold dF
  refine Continuous.div (by fun_prop) (by unfold Dfun; fun_prop) fun t => ?_
  have hD := Dfun_pos (θ := θ) ha hr hra t
  exact (mul_pos hD (sqrt_pos.mpr hD)).ne'

/-- `J'(ρ) = ∫_{−π}^{π} ∂_ρ (cos t / √D) dt`. -/
theorem hasDerivAt_Jint (ha : 0 < a) (hr : 0 < r) (hra : r ≤ a / 2) :
    HasDerivAt (Jint a θ) (∫ t in (-π)..π, dF a θ r t) r := by
  set Cb := (3 * r / 2 + 2 * a) / ((r / 2) ^ 2 * (r / 2))
  have hs : ball r (r / 2) ∈ 𝓝 r := ball_mem_nhds r (by positivity)
  have hmem : ∀ x ∈ ball r (r / 2), 0 < x ∧ x < a ∧ r / 2 < x ∧ x < 3 * r / 2 := by
    intro x hx
    rw [mem_ball, Real.dist_eq, abs_lt] at hx
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := -π) (b := π) (F := fun x t => cos t / √(Dfun a θ x t))
    (F' := fun x t => dF a θ x t) (bound := fun _ => Cb) hs
    (Filter.mem_of_superset hs fun x hx =>
      (continuous_integrand ha (hmem x hx).1 (hmem x hx).2.1).aestronglyMeasurable)
    ((continuous_integrand ha hr (by linarith)).intervalIntegrable _ _)
    (continuous_dF ha hr (by linarith)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t _ x hx => ?_) intervalIntegrable_const
    (Filter.Eventually.of_forall fun t _ x hx =>
      hasDerivAt_integrand ha (hmem x hx).1 (hmem x hx).2.1 t)
  · exact key.2
  · obtain ⟨hx0, hxa, hx1, hx2⟩ := hmem x hx
    have hD := Dfun_pos (θ := θ) ha hx0 hxa t
    have hc := one_sub_cos_nonneg t
    have hDx : x ^ 2 ≤ Dfun a θ x t := by
      have hR : 0 < a + x * cos θ := by nlinarith [neg_one_le_cos θ]
      simp only [Dfun]; nlinarith [mul_nonneg (mul_nonneg ha.le hR.le) hc]
    have hsx : x ≤ √(Dfun a θ x t) :=
      calc x = √(x ^ 2) := (sqrt_sq hx0.le).symm
        _ ≤ _ := sqrt_le_sqrt hDx
    have hnum : |cos t * (x + a * cos θ * (1 - cos t))| ≤ 3 * r / 2 + 2 * a := by
      rw [abs_mul]
      have h1 : |x + a * cos θ * (1 - cos t)| ≤ x + 2 * a := by
        have h2 : |a * cos θ * (1 - cos t)| ≤ 2 * a := by
          rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_nonneg hc]
          have h4 : 1 - cos t ≤ 2 := by linarith [neg_one_le_cos t]
          have h3 : |cos θ| * (1 - cos t) ≤ 1 * 2 :=
            mul_le_mul (abs_cos_le_one θ) h4 hc zero_le_one
          nlinarith [mul_le_mul_of_nonneg_left h3 ha.le]
        calc |x + a * cos θ * (1 - cos t)| ≤ |x| + |a * cos θ * (1 - cos t)| := abs_add_le _ _
          _ ≤ x + 2 * a := by rw [abs_of_pos hx0]; linarith
      calc |cos t| * |x + a * cos θ * (1 - cos t)| ≤ 1 * (x + 2 * a) :=
            mul_le_mul (abs_cos_le_one t) h1 (abs_nonneg _) zero_le_one
        _ ≤ 3 * r / 2 + 2 * a := by linarith
    simp only [dF, Real.norm_eq_abs, abs_div, abs_neg, Cb]
    rw [abs_of_pos (mul_pos hD (sqrt_pos.mpr hD))]
    apply div_le_div₀ (by positivity) hnum (by positivity)
    have h1 : (r / 2) ^ 2 ≤ Dfun a θ x t := le_trans (by nlinarith) hDx
    exact mul_le_mul h1 (by linarith) (by positivity) hD.le

end Deriv

/-! ## The radial derivative: `∂P/∂ρ = −μ₀ I a / (2πρ) + O(1 + |log (ρ / a)|)` -/

section DerivBound

variable {a θ r : ℝ}

/-- `cos t / D^{3/2} − 1 / B^{3/2}` with `B = ρ² + q t²`. -/
def errA (a θ r t : ℝ) : ℝ :=
  cos t / (Dfun a θ r t * √(Dfun a θ r t)) -
    1 / ((r ^ 2 + a * (a + r * cos θ) * t ^ 2) * √(r ^ 2 + a * (a + r * cos θ) * t ^ 2))

/-- `1 / B^{3/2}` with `B = ρ² + q t²`. -/
def bInv (a θ r t : ℝ) : ℝ :=
  1 / ((r ^ 2 + a * (a + r * cos θ) * t ^ 2) * √(r ^ 2 + a * (a + r * cos θ) * t ^ 2))

/-- `cos t (1 − cos t) / D^{3/2}`. -/
def errB (a θ r t : ℝ) : ℝ := cos t * (1 - cos t) / (Dfun a θ r t * √(Dfun a θ r t))

theorem continuous_bInv (hr : 0 < r) (hq : 0 < a * (a + r * cos θ)) :
    Continuous fun t => bInv a θ r t := by
  unfold bInv
  refine continuous_const.div (by fun_prop) fun t => ?_
  have : 0 < r ^ 2 + a * (a + r * cos θ) * t ^ 2 := by positivity
  exact (mul_pos this (sqrt_pos.mpr this)).ne'

theorem continuous_errB (ha : 0 < a) (hr : 0 < r) (hra : r < a) :
    Continuous fun t => errB a θ r t := by
  unfold errB
  refine Continuous.div (by fun_prop) (by unfold Dfun; fun_prop) fun t => ?_
  have hD := Dfun_pos (θ := θ) ha hr hra t
  exact (mul_pos hD (sqrt_pos.mpr hD)).ne'

theorem continuous_errA (ha : 0 < a) (hr : 0 < r) (hra : r < a)
    (hq : 0 < a * (a + r * cos θ)) : Continuous fun t => errA a θ r t := by
  have h1 : Continuous fun t => cos t / (Dfun a θ r t * √(Dfun a θ r t)) := by
    refine Continuous.div (by fun_prop) (by unfold Dfun; fun_prop) fun t => ?_
    have hD := Dfun_pos (θ := θ) ha hr hra t
    exact (mul_pos hD (sqrt_pos.mpr hD)).ne'
  exact h1.sub (continuous_bInv hr hq)

theorem integral_bInv (hr : 0 < r) (hq : 0 < a * (a + r * cos θ)) :
    ∫ t in (-π)..π, bInv a θ r t =
      2 * π / (r ^ 2 * √(r ^ 2 + a * (a + r * cos θ) * π ^ 2)) := by
  unfold bInv
  exact integral_inv_mul_sqrt hr hq

/-- `ρ ∂_ρ` splits as `−ρ errA − ρ / B^{3/2} − a cos θ errB`. -/
theorem dF_eq (a θ r t : ℝ) :
    dF a θ r t = -(r * errA a θ r t) - r * bInv a θ r t - a * cos θ * errB a θ r t := by
  simp only [dF, errA, bInv, errB]
  ring

/-- `|J(ρ)| ≤ (2/a)(2π(1 + π²/2) + 2(|log a| + |log 4π|) + 2|log ρ|)`. -/
theorem abs_Jint_le (ha : 0 < a) (hr : 0 < r) (hra : r ≤ a / 2) :
    |Jint a θ r| ≤ 2 / a * (2 * π * (1 + π ^ 2 / 2) +
      2 * (|log a| + |log (2 * (2 * π))|) + 2 * |log r|) := by
  obtain ⟨hq1, hq2, -⟩ := q_bounds (θ := θ) ha hr hra
  obtain ⟨-, hs2⟩ := sqrt_q_bounds (θ := θ) ha hr hra
  have hq : 0 < a * (a + r * cos θ) := by nlinarith
  have hJ := Jint_sub_le (θ := θ) ha hr hra
  set q := a * (a + r * cos θ)
  have hsq : 0 < √q := sqrt_pos.mpr hq
  have hsqa : a / 2 ≤ √q := by have := (abs_le.mp hs2).1; linarith
  set L := log (√q * π + √(r ^ 2 + q * π ^ 2))
  have hL : |L| ≤ |log a| + |log (2 * (2 * π))| := by
    have hpi : 3 < π := pi_gt_three
    have hπ2 : 9 ≤ π ^ 2 := by nlinarith
    have hr2 : r ^ 2 ≤ a ^ 2 / 4 := by nlinarith
    refine abs_log_sum_le ha hq ?_ ?_ (by positivity)
    · nlinarith [mul_le_mul_of_nonneg_left hπ2 hq.le]
    · nlinarith [mul_le_mul_of_nonneg_right hq2 (sq_nonneg π), mul_le_mul_of_nonneg_left hπ2
        (sq_nonneg a)]
  set M := 2 * π * (1 + π ^ 2 / 2) + 2 * (|log a| + |log (2 * (2 * π))|) + 2 * |log r| with hMdef
  have hM : 0 ≤ M := by positivity
  set X := 2 / √q * (L - log r)
  have e1 : |Jint a θ r - X| * √q ≤ 2 * π * (1 + π ^ 2 / 2) := by
    have := mul_le_mul_of_nonneg_right hJ hsq.le
    rwa [show 2 * π * ((1 + π ^ 2 / 2) / √q) * √q = 2 * π * (1 + π ^ 2 / 2) by
      field_simp] at this
  have e2 : |X| * √q ≤ 2 * (|L| + |log r|) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / √q),
      show 2 / √q * |L - log r| * √q = 2 * |L - log r| by field_simp]
    have := abs_sub L (log r)
    linarith
  have e3 : |Jint a θ r| ≤ |Jint a θ r - X| + |X| := by
    calc |Jint a θ r| = |(Jint a θ r - X) + X| := by rw [sub_add_cancel]
      _ ≤ _ := abs_add_le _ _
  have h1 : |Jint a θ r| * √q ≤ M := by
    have := mul_le_mul_of_nonneg_right e3 hsq.le
    rw [add_mul] at this
    linarith [hMdef]
  calc |Jint a θ r| ≤ M / √q := by rw [le_div_iff₀ hsq]; exact h1
    _ ≤ M / (a / 2) := div_le_div_of_nonneg_left hM (by positivity) hsqa
    _ = 2 / a * M := by field_simp

/-- `|ρ ∫ errA| ≤ 2π (1/2 + π⁴/8) / q`. -/
theorem abs_int_errA_le (ha : 0 < a) (hr : 0 < r) (hra : r ≤ a / 2) :
    |r * ∫ t in (-π)..π, errA a θ r t| ≤
      2 * π * ((1 / 2 + π ^ 4 / 8) / (a * (a + r * cos θ))) := by
  obtain ⟨hq1, -, -⟩ := q_bounds (θ := θ) ha hr hra
  have hq : 0 < a * (a + r * cos θ) := by nlinarith
  rw [← intervalIntegral.integral_const_mul]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -π) (b := π)
    (C := (1 / 2 + π ^ 4 / 8) / (a * (a + r * cos θ)))
    (f := fun t => r * errA a θ r t)
    fun t ht => by
      rw [uIoc_of_le (by linarith [pi_pos])] at ht
      have htπ : |t| ≤ π := abs_le.mpr ⟨ht.1.le, ht.2⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr]
      exact abs_sub_inv_pow_le hr hq htπ
  rw [Real.norm_eq_abs, show |π - -π| = 2 * π by rw [abs_of_pos (by linarith [pi_pos])]; ring]
    at this
  linarith

/-- `|∫ errB| ≤ (1/2q)(2π/a)(|log a| + |log 6| + |log ρ|)`. -/
theorem abs_int_errB_le (ha : 0 < a) (hr : 0 < r) (hra : r ≤ a / 2) :
    |∫ t in (-π)..π, errB a θ r t| ≤
      1 / (2 * (a * (a + r * cos θ))) * (2 * π / a * (|log a| + |log (2 * 3)| + |log r|)) := by
  obtain ⟨hq1, hq2, -⟩ := q_bounds (θ := θ) ha hr hra
  have hq : 0 < a * (a + r * cos θ) := by nlinarith
  have hD : ∀ t, 0 < Dfun a θ r t := Dfun_pos ha hr (by linarith)
  have hf := continuous_errB (θ := θ) ha hr (by linarith)
  set q := a * (a + r * cos θ) with hqdef
  set c := 4 * q / π ^ 2 with hcdef
  have hc : 0 < c := by positivity
  have hcπ : c * π ^ 2 = 4 * q := by rw [hcdef]; field_simp
  have hg : Continuous fun t : ℝ => 1 / (2 * q) * (1 / √(r ^ 2 + c * t ^ 2)) :=
    continuous_const.mul (continuous_const.div (by fun_prop) fun t =>
      (sqrt_pos.mpr (by positivity)).ne')
  have hπ : -π ≤ π := by linarith [pi_pos]
  have h1 : |∫ t in (-π)..π, errB a θ r t| ≤
      ∫ t in (-π)..π, 1 / (2 * q) * (1 / √(r ^ 2 + c * t ^ 2)) := by
    refine (intervalIntegral.abs_integral_le_integral_abs hπ).trans ?_
    refine intervalIntegral.integral_mono_on hπ (hf.abs.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _) fun t ht => ?_
    have htπ : |t| ≤ π := abs_le.mpr ht
    have hD' : 0 < Dfun a θ r t * √(Dfun a θ r t) := mul_pos (hD t) (sqrt_pos.mpr (hD t))
    simp only [errB]
    rw [abs_div, abs_mul, abs_of_nonneg (one_sub_cos_nonneg t), abs_of_pos hD']
    calc |cos t| * (1 - cos t) / (Dfun a θ r t * √(Dfun a θ r t))
        ≤ 1 * (1 - cos t) / (Dfun a θ r t * √(Dfun a θ r t)) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (abs_cos_le_one t) (one_sub_cos_nonneg t)) hD'.le
      _ = (1 - cos t) / (Dfun a θ r t * √(Dfun a θ r t)) := by rw [one_mul]
      _ ≤ _ := one_sub_cos_div_le hr hq htπ
  rw [intervalIntegral.integral_const_mul, integral_inv_sqrt hr hc] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  -- the logarithm
  have hpi : 3 < π := pi_gt_three
  have hLc : |log (√c * π + √(r ^ 2 + c * π ^ 2))| ≤ |log a| + |log (2 * 3)| := by
    refine abs_log_sum_le ha hc (by rw [hcπ]; nlinarith) ?_ (by norm_num)
    rw [hcπ]
    nlinarith
  have hsc : a / π ≤ √c :=
    calc a / π = √((a / π) ^ 2) := (sqrt_sq (by positivity)).symm
      _ ≤ √c := by
        apply sqrt_le_sqrt
        rw [div_pow, hcdef]
        exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have h2 : 2 / √c ≤ 2 * π / a := by
    calc 2 / √c ≤ 2 / (a / π) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hsc
      _ = 2 * π / a := by field_simp
  have h3 : log (√c * π + √(r ^ 2 + c * π ^ 2)) - log r ≤
      |log a| + |log (2 * 3)| + |log r| := by
    have := le_abs_self (log (√c * π + √(r ^ 2 + c * π ^ 2)))
    have := neg_abs_le (log r)
    linarith
  calc 2 / √c * (log (√c * π + √(r ^ 2 + c * π ^ 2)) - log r)
      ≤ 2 / √c * (|log a| + |log (2 * 3)| + |log r|) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ 2 * π / a * (|log a| + |log (2 * 3)| + |log r|) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)

/-- `|2/ρ − 2π R / (ρ √(ρ² + q π²))| ≤ 7 / a`. -/
theorem abs_two_div_sub_le (ha : 0 < a) (hr : 0 < r) (hra : r ≤ a / 2) :
    |2 / r - 2 * π * (a + r * cos θ) / (r * √(r ^ 2 + a * (a + r * cos θ) * π ^ 2))| ≤
      7 / a := by
  have hc1 := neg_one_le_cos θ
  have hc2 := cos_le_one θ
  set R := a + r * cos θ with hRdef
  have hRa : a / 2 ≤ R := by nlinarith
  have hR : 0 < R := by linarith
  have hq : 0 < a * R := by positivity
  set S := √(r ^ 2 + a * R * π ^ 2)
  have hS2 : S ^ 2 = r ^ 2 + a * R * π ^ 2 := sq_sqrt (by positivity)
  have hS : 0 < S := sqrt_pos.mpr (by positivity)
  have hpi : 3 < π := pi_gt_three
  have hpi0 : 0 < π := pi_pos
  have hid : 2 / r - 2 * π * R / (r * S) = 2 * (r - π ^ 2 * R * cos θ) / (S * (S + π * R)) := by
    rw [div_sub_div _ _ hr.ne' (by positivity), div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (2 * r * S) * hS2 - (2 * r * S * π ^ 2 * R) * hRdef
  have hden : 0 < S * (S + π * R) := by positivity
  rw [hid, abs_div, abs_of_pos hden, div_le_iff₀ hden]
  have hnum : |2 * (r - π ^ 2 * R * cos θ)| ≤ 2 * r + 2 * π ^ 2 * R := by
    have hp : 0 ≤ π ^ 2 * R := by positivity
    have u1 := mul_le_mul_of_nonneg_left hc2 hp
    have u2 := mul_le_mul_of_nonneg_left hc1 hp
    rw [abs_le]
    constructor <;> nlinarith
  have hSS : a * R * π ^ 2 ≤ S * (S + π * R) := by
    nlinarith [mul_pos hS (mul_pos hpi0 hR), sq_nonneg r]
  have h7 : 7 / a * (a * R * π ^ 2) = 7 * R * π ^ 2 := by field_simp
  have := mul_le_mul_of_nonneg_left hSS (by positivity : (0 : ℝ) ≤ 7 / a)
  rw [h7] at this
  have hπ2 : 9 ≤ π ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hπ2 hR.le]

/-- **The radial derivative of the flux near the wire** (paper, Example [loop]): uniformly in
`θ` and `φ`, `∂P/∂ρ = −μ₀ I a / (2πρ) + O(1 + |log (ρ / a)|)` as `ρ → 0`, where
`R = a + ρ cos θ`, `z = z₀ + ρ sin θ`. -/
theorem loopFlux_deriv_asymptotic (ha : 0 < a) (μ₀ I z₀ : ℝ) : ∃ C, ∀ ρ, 0 < ρ → ρ ≤ a / 2 →
    ∀ θ φ, ∃ P', HasDerivAt (fun r => loopFlux μ₀ I a z₀
        (cylPoint (a + r * cos θ) φ (z₀ + r * sin θ))) P' ρ ∧
      |P' + μ₀ * I * a / (2 * π * ρ)| ≤ C * (1 + |log (ρ / a)|) := by
  set k := μ₀ * I * a / (4 * π) with hk
  set A := 2 / a * (2 * π * (1 + π ^ 2 / 2) + 2 * (|log a| + |log (2 * (2 * π))|)) +
    2 * π * (1 / 2 + π ^ 4 / 8) / a + 7 / a + π / a * (|log a| + |log (2 * 3)|) with hAdef
  set B := 4 / a + π / a with hBdef
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  refine ⟨|k| * (A + B * |log a| + B), fun r hr hra θ φ => ?_⟩
  have hra' : r < a := by linarith
  obtain ⟨hq1, -, -⟩ := q_bounds (θ := θ) ha hr hra
  have hq : 0 < a * (a + r * cos θ) := by nlinarith
  have hJ := abs_Jint_le (θ := θ) ha hr hra
  have hIA := abs_int_errA_le (θ := θ) ha hr hra
  have hIB := abs_int_errB_le (θ := θ) ha hr hra
  have hT := abs_two_div_sub_le (θ := θ) ha hr hra
  have hIG := integral_bInv hr hq
  -- the derivative
  have hJd := hasDerivAt_Jint (θ := θ) ha hr hra
  have hRd : HasDerivAt (fun x => a + x * cos θ) (cos θ) r :=
    (((hasDerivAt_id' r).mul_const (cos θ)).const_add a).congr_deriv (one_mul _)
  have hg : HasDerivAt (fun x => k * (a + x * cos θ) * Jint a θ x)
      (k * (cos θ * Jint a θ r + (a + r * cos θ) * ∫ t in (-π)..π, dF a θ r t)) r := by
    have := (hRd.const_mul k).mul hJd
    refine this.congr_deriv ?_
    ring
  have hev : (fun x => loopFlux μ₀ I a z₀ (cylPoint (a + x * cos θ) φ (z₀ + x * sin θ))) =ᶠ[𝓝 r]
      fun x => k * (a + x * cos θ) * Jint a θ x := by
    filter_upwards [Ioo_mem_nhds hr hra'] with x hx
    rw [loopFlux_near ha hx.1 hx.2, hk]
    ring
  refine ⟨_, hg.congr_of_eventuallyEq hev, ?_⟩
  -- splitting `J'`
  have iA := ((continuous_errA (θ := θ) ha hr hra' hq).intervalIntegrable (μ := volume) (-π) π)
  have iG := ((continuous_bInv (θ := θ) hr hq).intervalIntegrable (μ := volume) (-π) π)
  have iB := ((continuous_errB (θ := θ) ha hr hra').intervalIntegrable (μ := volume) (-π) π)
  have hint : ∫ t in (-π)..π, dF a θ r t = -(r * ∫ t in (-π)..π, errA a θ r t) -
      r * (∫ t in (-π)..π, bInv a θ r t) - a * cos θ * ∫ t in (-π)..π, errB a θ r t := by
    simp only [dF_eq]
    have j1 : IntervalIntegrable (fun t => -(r * errA a θ r t)) volume (-π) π :=
      (iA.const_mul r).neg
    have j2 : IntervalIntegrable (fun t => r * bInv a θ r t) volume (-π) π := iG.const_mul r
    have j3 : IntervalIntegrable (fun t => a * cos θ * errB a θ r t) volume (-π) π :=
      iB.const_mul _
    rw [intervalIntegral.integral_sub (j1.sub j2) j3, intervalIntegral.integral_sub j1 j2,
      intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hint, hIG]
  set R := a + r * cos θ with hRdef
  have hR : 0 < R := by nlinarith [neg_one_le_cos θ]
  set S := √(r ^ 2 + a * R * π ^ 2)
  have hS : 0 < S := sqrt_pos.mpr (by positivity)
  set J := Jint a θ r
  set IA := ∫ t in (-π)..π, errA a θ r t
  set IB := ∫ t in (-π)..π, errB a θ r t
  have hE : k * (cos θ * J + R * (-(r * IA) - r * (2 * π / (r ^ 2 * S)) - a * cos θ * IB)) +
      μ₀ * I * a / (2 * π * r) =
      k * (cos θ * J - R * (r * IA) - R * a * cos θ * IB + (2 / r - 2 * π * R / (r * S))) := by
    rw [hk]
    field_simp
    ring
  rw [hE, abs_mul]
  -- the four pieces
  have b1 : |cos θ * J| ≤ 2 / a * (2 * π * (1 + π ^ 2 / 2) +
      2 * (|log a| + |log (2 * (2 * π))|) + 2 * |log r|) := by
    rw [abs_mul]
    calc |cos θ| * |J| ≤ 1 * _ := mul_le_mul (abs_cos_le_one θ) hJ (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have b2 : |R * (r * IA)| ≤ 2 * π * (1 / 2 + π ^ 4 / 8) / a := by
    rw [abs_mul, abs_of_pos hR]
    calc R * |r * IA| ≤ R * (2 * π * ((1 / 2 + π ^ 4 / 8) / (a * R))) :=
          mul_le_mul_of_nonneg_left hIA hR.le
      _ = 2 * π * (1 / 2 + π ^ 4 / 8) / a := by field_simp
  have b3 : |R * a * cos θ * IB| ≤ π / a * (|log a| + |log (2 * 3)| + |log r|) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hR, abs_of_pos ha]
    calc R * a * |cos θ| * |IB| ≤ R * a * 1 *
          (1 / (2 * (a * R)) * (2 * π / a * (|log a| + |log (2 * 3)| + |log r|))) := by
          gcongr
          exact abs_cos_le_one θ
      _ = π / a * (|log a| + |log (2 * 3)| + |log r|) := by field_simp
  have hsum : |cos θ * J - R * (r * IA) - R * a * cos θ * IB + (2 / r - 2 * π * R / (r * S))| ≤
      A + B * |log r| := by
    have t1 := abs_add_le (cos θ * J - R * (r * IA) - R * a * cos θ * IB)
      (2 / r - 2 * π * R / (r * S))
    have t2 := abs_sub (cos θ * J - R * (r * IA)) (R * a * cos θ * IB)
    have t3 := abs_sub (cos θ * J) (R * (r * IA))
    have hAB : A + B * |log r| = 2 / a * (2 * π * (1 + π ^ 2 / 2) +
        2 * (|log a| + |log (2 * (2 * π))|) + 2 * |log r|) +
        2 * π * (1 / 2 + π ^ 4 / 8) / a + π / a * (|log a| + |log (2 * 3)| + |log r|) +
        7 / a := by
      rw [hAdef, hBdef]; ring
    rw [hAB]
    linarith
  -- `|log ρ| ≤ |log (ρ / a)| + |log a|`
  have hlogr : |log r| ≤ |log (r / a)| + |log a| := by
    rw [log_div hr.ne' ha.ne']
    calc |log r| = |(log r - log a) + log a| := by rw [sub_add_cancel]
      _ ≤ _ := abs_add_le _ _
  have hx := abs_nonneg (log (r / a))
  have h1 : A + B * |log r| ≤ (A + B * |log a| + B) * (1 + |log (r / a)|) := by
    have e : (A + B * |log a| + B) * (1 + |log (r / a)|) = A + B * |log a| + B +
        A * |log (r / a)| + B * |log a| * |log (r / a)| + B * |log (r / a)| := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hlogr hB
    rw [mul_add] at this
    linarith [mul_nonneg hA hx, mul_nonneg (mul_nonneg hB (abs_nonneg (log a))) hx]
  calc |k| * |cos θ * J - R * (r * IA) - R * a * cos θ * IB + (2 / r - 2 * π * R / (r * S))|
      ≤ |k| * (A + B * |log r|) := mul_le_mul_of_nonneg_left hsum (abs_nonneg k)
    _ ≤ |k| * ((A + B * |log a| + B) * (1 + |log (r / a)|)) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg k)
    _ = _ := by ring

end DerivBound

end PlasmaLean.Fields.Loop
