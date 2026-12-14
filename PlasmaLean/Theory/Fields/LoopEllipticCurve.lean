/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.LoopAsymptotics
public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The flux of the circular loop is an elliptic period (paper, Example [loop])

With `d± = (R ± a)² + (z − z₀)²` and `0 < d₋ < d₊`, the substitution `x = tan² (t/2)` turns the
elliptic-integral formula `loopFlux_cyl` into

  `P = μ₀ I a R / (π √d₊) · ∫_{x > 0} (1 − x)/(1 + x) · dx / √(Ψ₂(x))`
  (`loopFlux_eq_curve_integral`),

where `Ψ₂(x) = 4 x (x + 1)(x + δ)`, `δ = d₋ / d₊ ∈ (0, 1)`, is the `2`-torsion polynomial
`WeierstrassCurve.Ψ₂Sq` of the Weierstrass curve `E_δ : y² = x (x + 1)(x + δ)` (`loopCurve`).
The curve is nonsingular, with discriminant `16 δ² (1 − δ)²` (`isElliptic_loopCurve`).

Since `dx / √Ψ₂ = dx / 2y` is the invariant differential `ω` of `E_δ` and `Ψ₂ > 0` exactly for
`x > 0` on the unbounded branch (`loopCurve_Ψ₂Sq_pos`), the integral is half the integral of the
meromorphic differential `f ω`, `f = (1 − x)/(1 + x)`, over the identity component of `E_δ(ℝ)`
(the closed real cycle through the point at infinity, traversed by both signs of `y`). Thus the
flux is a period of a meromorphic differential on an elliptic curve. Writing
`f = −1 + 2/(x + 1)` splits `f ω` into a holomorphic differential and one with a double pole and no
residue at the `2`-torsion point `(−1, 0)`, which lies off the cycle.

The paper uses `u = tan (t/2)` and the quartic `y² = (1 + u²)(d₋ + d₊ u²)`. That quartic is even,
and `x = u²` gives the cubic model used here.
-/

open Set MeasureTheory Real

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.Loop

open PlasmaLean.Geometry PlasmaLean.Contract

/-! ## The substitution `x = tan² (t/2)` -/

/-- `tan² (t/2) = (1 − cos t)/(1 + cos t)`. -/
def tanSq (t : ℝ) : ℝ := (1 - cos t) / (1 + cos t)

theorem cos_bounds_of_mem {t : ℝ} (ht : t ∈ Ioo 0 π) : -1 < cos t ∧ cos t < 1 := by
  constructor
  · have := cos_lt_cos_of_nonneg_of_le_pi ht.1.le le_rfl ht.2
    rwa [cos_pi] at this
  · have := cos_lt_cos_of_nonneg_of_le_pi le_rfl ht.2.le ht.1
    rwa [cos_zero] at this

theorem image_tanSq : tanSq '' Ioo 0 π = Ioi 0 := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨h1, h2⟩ := cos_bounds_of_mem ht
    exact div_pos (by linarith) (by linarith)
  · intro hx
    rw [mem_Ioi] at hx
    have hc1 : -1 < (1 - x) / (1 + x) := by
      rw [lt_div_iff₀ (by linarith)]; linarith
    have hc2 : (1 - x) / (1 + x) < 1 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    refine ⟨arccos ((1 - x) / (1 + x)), ⟨arccos_pos.mpr hc2, arccos_lt_pi.mpr hc1⟩, ?_⟩
    rw [tanSq, cos_arccos hc1.le hc2.le]
    field_simp
    ring

theorem injOn_tanSq : InjOn tanSq (Ioo 0 π) := by
  intro t₁ h₁ t₂ h₂ h
  obtain ⟨a₁, b₁⟩ := cos_bounds_of_mem h₁
  obtain ⟨a₂, b₂⟩ := cos_bounds_of_mem h₂
  have hc : cos t₁ = cos t₂ := by
    simp only [tanSq] at h
    rw [div_eq_div_iff (by linarith) (by linarith)] at h
    linarith
  exact injOn_cos ⟨h₁.1.le, h₁.2.le⟩ ⟨h₂.1.le, h₂.2.le⟩ hc

theorem hasDerivAt_tanSq {t : ℝ} (ht : 1 + cos t ≠ 0) :
    HasDerivAt tanSq (2 * sin t / (1 + cos t) ^ 2) t := by
  have := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_cos t)).div
    ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_cos t)) ht
  refine this.congr_deriv ?_
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- The integrand after the substitution. -/
def curveIntegrand (s p x : ℝ) : ℝ :=
  (1 - x) / (1 + x) / √(x * (1 + x) * ((s - p) + (s + p) * x))

theorem curveIntegrand_tanSq {s p t : ℝ} (hp : 0 < p) (hps : p < s) (ht : t ∈ Ioo 0 π) :
    |2 * sin t / (1 + cos t) ^ 2| • curveIntegrand s p (tanSq t) = cos t / √(s - p * cos t) := by
  obtain ⟨h1, h2⟩ := cos_bounds_of_mem ht
  have hsn : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hc : 0 < 1 + cos t := by linarith
  have hE : 0 < s - p * cos t := by nlinarith
  have hsE : 0 < √(s - p * cos t) := sqrt_pos.mpr hE
  have hx : (1 - tanSq t) / (1 + tanSq t) = cos t := by
    unfold tanSq; field_simp; ring
  have hQ : tanSq t * (1 + tanSq t) * ((s - p) + (s + p) * tanSq t) =
      (2 * sin t * √(s - p * cos t) / (1 + cos t) ^ 2) ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, sq_sqrt hE.le, sin_sq]
    unfold tanSq
    field_simp
    ring
  rw [curveIntegrand, hx, hQ, sqrt_sq (by positivity), abs_of_pos (by positivity), smul_eq_mul]
  field_simp

/-- `∫₀^π cos t / √(s − p cos t) dt = ∫_{x > 0} (1 − x)/(1 + x) / √(x(1 + x)(s − p + (s + p)x))`,
by `x = tan² (t/2)`. -/
theorem integral_Ioi_curveIntegrand {s p : ℝ} (hp : 0 < p) (hps : p < s) :
    ∫ x in Ioi 0, curveIntegrand s p x = ∫ t in (0 : ℝ)..π, cos t / √(s - p * cos t) := by
  rw [intervalIntegral.integral_of_le pi_pos.le, integral_Ioc_eq_integral_Ioo, ← image_tanSq,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun t ht => (hasDerivAt_tanSq (by linarith [(cos_bounds_of_mem ht).1])).hasDerivWithinAt)
      injOn_tanSq]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht => curveIntegrand_tanSq hp hps ht

/-- `∫₀^{2π} = 2 ∫₀^π` for an integrand even about `π`. -/
theorem integral_two_pi_eq {s p : ℝ} (hp : 0 < p) (hps : p < s) :
    ∫ t in (0 : ℝ)..2 * π, cos t / √(s - p * cos t) =
      2 * ∫ t in (0 : ℝ)..π, cos t / √(s - p * cos t) := by
  have hE : ∀ t, 0 < s - p * cos t := fun t => by nlinarith [cos_le_one t]
  have hc : Continuous fun t => cos t / √(s - p * cos t) :=
    continuous_cos.div (by fun_prop) fun t => (sqrt_pos.mpr (hE t)).ne'
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := π) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have h := intervalIntegral.integral_comp_sub_left (fun t => cos t / √(s - p * cos t))
    (a := 0) (b := π) (2 * π)
  simp only [cos_two_pi_sub, sub_zero] at h
  rw [show 2 * π - π = π by ring] at h
  rw [← h]
  ring

/-! ## The Weierstrass curve -/

/-- The Weierstrass curve `y² = x (x + 1)(x + δ)`. -/
def loopCurve (δ : ℝ) : WeierstrassCurve ℝ := ⟨0, 1 + δ, 0, δ, 0⟩

theorem loopCurve_Ψ₂Sq (δ x : ℝ) : (loopCurve δ).Ψ₂Sq.eval x = 4 * x * (x + 1) * (x + δ) := by
  simp [WeierstrassCurve.Ψ₂Sq, loopCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆]
  ring

theorem loopCurve_Δ (δ : ℝ) : (loopCurve δ).Δ = 16 * δ ^ 2 * (1 - δ) ^ 2 := by
  simp [WeierstrassCurve.Δ, loopCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- For `0 < δ < 1` the curve is nonsingular: the roots `−1 < −δ < 0` of `Ψ₂` are distinct. -/
theorem isElliptic_loopCurve {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) : (loopCurve δ).IsElliptic :=
  ⟨by
    rw [loopCurve_Δ]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero 2 h0.ne')) (pow_ne_zero 2 (by linarith)))⟩

/-- `Ψ₂ > 0` on `x > 0`: `0` is the largest root and `(0, ∞)` is the unbounded real branch. -/
theorem loopCurve_Ψ₂Sq_pos {δ x : ℝ} (h0 : 0 < δ) (hx : 0 < x) :
    0 < (loopCurve δ).Ψ₂Sq.eval x := by
  rw [loopCurve_Ψ₂Sq]
  positivity

/-! ## The flux -/

/-- **The flux of the circular loop as an elliptic period** (paper, Example [loop]). With
`d± = (R ± a)² + (z − z₀)²` and `δ = d₋ / d₊`, off the wire and the axis,
`P = μ₀ I a R / (π √d₊) · ∫_{x > 0} (1 − x)/(1 + x) / √(Ψ₂(x))` with `Ψ₂` the `2`-torsion
polynomial of `loopCurve δ`. -/
theorem loopFlux_eq_curve_integral {μ₀ I a z₀ R φ z : ℝ} (ha : 0 < a) (hR : 0 < R)
    (hd : 0 < (R - a) ^ 2 + (z - z₀) ^ 2) :
    loopFlux μ₀ I a z₀ (cylPoint R φ z) =
      μ₀ * I * a * R / (π * √((R + a) ^ 2 + (z - z₀) ^ 2)) *
        ∫ x in Ioi 0, (1 - x) / (1 + x) / √((loopCurve (((R - a) ^ 2 + (z - z₀) ^ 2) /
          ((R + a) ^ 2 + (z - z₀) ^ 2))).Ψ₂Sq.eval x) := by
  set s := R ^ 2 + a ^ 2 + (z - z₀) ^ 2
  set p := 2 * a * R
  have hp : 0 < p := by positivity
  have hm : s - p = (R - a) ^ 2 + (z - z₀) ^ 2 := by ring
  have hpl : s + p = (R + a) ^ 2 + (z - z₀) ^ 2 := by ring
  have hps : p < s := by linarith
  have hsp : 0 < s + p := by linarith
  -- off the wire
  have hx : OffWire a z₀ (cylPoint R φ z) := by
    intro t h
    have hn := norm_cylPoint_sub (a := a) (z₀ := z₀) R φ z t
    rw [h, norm_zero] at hn
    have hpos : 0 < R ^ 2 + a ^ 2 + (z - z₀) ^ 2 - 2 * a * R * cos (t - φ) := by
      nlinarith [cos_le_one (t - φ)]
    exact (sqrt_pos.mpr hpos).ne' hn.symm
  rw [loopFlux_cyl hx, integral_two_pi_eq hp hps, ← integral_Ioi_curveIntegrand hp hps,
    ← hm, ← hpl]
  -- the curve integrand
  have hcongr : ∀ x, curveIntegrand s p x = 2 / √(s + p) *
      ((1 - x) / (1 + x) / √((loopCurve ((s - p) / (s + p))).Ψ₂Sq.eval x)) := fun x => by
    have hprod : x * (1 + x) * ((s - p) + (s + p) * x) =
        (s + p) / 4 * (loopCurve ((s - p) / (s + p))).Ψ₂Sq.eval x := by
      rw [loopCurve_Ψ₂Sq]
      field_simp
      ring
    rw [curveIntegrand, hprod, sqrt_mul (by positivity), sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4),
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    have : 0 < √(s + p) := sqrt_pos.mpr hsp
    rcases eq_or_ne (√((loopCurve ((s - p) / (s + p))).Ψ₂Sq.eval x)) 0 with h0 | h0
    · simp [h0]
    · field_simp
  simp_rw [hcongr]
  rw [integral_const_mul]
  have : 0 < √(s + p) := sqrt_pos.mpr hsp
  field_simp
  ring

end PlasmaLean.Fields.Loop
