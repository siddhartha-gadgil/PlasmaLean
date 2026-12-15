/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PlasmaLean.Theory.Fields.BiotSavart

/-!
# Pressure equality and the current obstruction: the elementary parts (Q-10, N-220)

Source: "Proofs for PlasmaLean" (15 December 2026), Q-10, pp. 7–12, assessed in N-220.

The existence theorem for pressure equality (Schauder fixed point with certified barriers), the
interval certificates (51 860 intervals, supersolution `f`, fusion power) and global existence of
the radial scalar evolution are not formalized here. This module proves the elementary steps.

* `U_hasDerivAt`, `steady_iff`: with `n = d/T` and `u = U(T)`, `U′ = Φ′/T`, the steady heat
  equation becomes `χ (g u″ + (h + g d′/d) u′) + d R/T² = 0`; the density leaves the operator.
* `decay_rate`, `energy_rate`: the rate arithmetic of the stability argument.
* Similarity `x′ = r x`: `lorentz_scaling` (Lorentz orbits `x′(t) = r x(t/r)` in `B′ = B(·/r)/r`),
  `pressure_gradient_scaling`, `force_balance_scaling`, `heat_scaling`, `power_scaling`.
* Current obstruction: `gradShafranov` (`Δ*Ψ = 3AR²/L²` for the zero-offset Solov'ev family),
  `current_eq` (`|I| = 3|A|V/(2πμ₀L²)` from Pappus), and the bounds `current_ref_gt`
  (`> 10.6` MA), `current_conservative_gt` (`> 3.68` MA), `minimiser` (`q = 24/55`) and
  `current_sharp_gt` (`> 6.29` MA).
-/

@[expose] public section
noncomputable section

open Real MeasureTheory

namespace PlasmaLean.Design.PressureEqualityQ10

/-! ### Constants (SI; temperatures in keV, densities in `10²⁰ m⁻³`) -/

/-- `μ₀` as fixed by the source. -/
def mu0 : ℝ := 1.25663706e-6

/-- `C = (113/60) 10²⁰ k`, `k = 1.602176634 × 10⁻¹⁶` J/keV. -/
def C : ℝ := 113 / 60 * 10 ^ 20 * 1.602176634e-16

/-- Central pressure of the zero-offset equilibrium. -/
def p0 : ℝ := 147 / (256 * mu0)

/-- Normalized pressure profile `d(s) = (p₀/C)(1 − 11 s/12)`. -/
def d (s : ℝ) : ℝ := p0 / C * (1 - 11 * s / 12)

/-- Pressure needed by the fuel and temperature floors, `P = C (10)(0.5/0.43)`. -/
def P : ℝ := C * 10 * (0.5 / 0.43)

theorem p0_eq : p0 = 3 * (7 / 4 : ℝ) ^ 2 / (16 * mu0) := by
  rw [p0]; ring

/-- The zero-offset equilibrium needs more than 38 kPa at the edge. -/
theorem edge_pressure_gt : 38000 < C * d 1 := by
  simp only [C, d, p0, mu0]; norm_num

/-- The original density `0.9(1 − 0.8)/(1 − 0.3)` at an edge temperature at most 1.5 keV gives
less than 12 kPa. -/
theorem original_edge_pressure_lt {T : ℝ} (hT : T ≤ 1.5) :
    C * (0.9 * (1 - 0.8) / (1 - 0.3)) * T < 12000 := by
  have : C * (0.9 * (1 - 0.8) / (1 - 0.3)) * 1.5 < 12000 := by simp only [C]; norm_num
  have hC : 0 ≤ C * (0.9 * (1 - 0.8) / (1 - 0.3)) := by simp only [C]; norm_num
  nlinarith

theorem P_gt : 350000 < P := by simp only [P, C]; norm_num

/-- On `s ≤ 0.12` the profile exceeds 13.47. -/
theorem d_gt {s : ℝ} (hs : s ≤ 0.12) : 13.47 < d s := by
  have hpos : 0 < p0 / C := by simp only [p0, C, mu0]; norm_num
  have : 13.47 < p0 / C * (1 - 11 * 0.12 / 12) := by simp only [p0, C, mu0]; norm_num
  calc (13.47 : ℝ) < p0 / C * (1 - 11 * 0.12 / 12) := this
    _ ≤ d s := by rw [d]; gcongr

/-- Rescaled fuel density per isotope exceeds `5 × 10¹⁹ m⁻³` (in units of `10²⁰`): with
`n = d/T`, `T < 17`, `d > 13.47` and the factor `1/r² = 3/2`. -/
theorem fuel_density_gt {n : ℝ} (hn : 13.47 / 17 < n) : 0.5 < 0.43 * (3 / 2) * n := by
  nlinarith

/-- The hot volume after rescaling: `0.12 · 1599 · (2/3)^{3/2} > 104` m³. -/
theorem hot_volume_gt : 104 < 0.12 * 1599 * ((2 / 3) * √(2 / 3)) := by
  have h : (0.8164 : ℝ) < √(2 / 3) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  nlinarith

/-! ### The change of variable -/

/-- `U(T) = log T/10 + T²/200`. -/
def U (T : ℝ) : ℝ := Real.log T / 10 + T ^ 2 / 200

/-- `Φ(T) = T/10 + T³/300`. -/
def Φ (T : ℝ) : ℝ := T / 10 + T ^ 3 / 300

theorem Φ_hasDerivAt (T : ℝ) : HasDerivAt Φ (1 / 10 + T ^ 2 / 100) T := by
  have := ((hasDerivAt_id T).div_const 10).add (((hasDerivAt_id T).pow 3).div_const 300)
  convert this using 1
  · rfl
  · simp; ring

/-- **`U′ = Φ′/T`.** -/
theorem U_hasDerivAt {T : ℝ} (hT : 0 < T) : HasDerivAt U ((1 / 10 + T ^ 2 / 100) / T) T := by
  have := ((Real.hasDerivAt_log hT.ne').div_const 10).add (((hasDerivAt_id T).pow 2).div_const 200)
  convert this using 1
  · rfl
  · simp; field_simp; ring

theorem U_strictMono : StrictMonoOn U (Set.Ioi 0) := by
  intro a ha b hb hab
  have h1 : Real.log a < Real.log b := Real.log_lt_log ha hab
  have h2 : a ^ 2 < b ^ 2 := by
    have : (0 : ℝ) ≤ a := le_of_lt ha
    nlinarith
  simp only [U]; linarith

/-- **The density leaves the operator.** At a point where `n = d/T`, the flux `W n g Φ(T)′`
equals `W g d u′` for `u = U(T)`. With `h = (Wg)′/W` the steady equation
`χ/(Wn) (W n g Φ(T)′)′ + n R = 0` is equivalent to
`χ (g u″ + (h + g d′/d) u′) + d R / T² = 0`. Here `W₁, g₁, d₁` are the derivatives of `W, g, d`
and `u₁, u₂` the first two derivatives of `u`. -/
theorem steady_iff {χ W W₁ g g₁ dd d₁ u₁ u₂ T R : ℝ} (hW : 0 < W) (hd : 0 < dd) (hT : 0 < T) :
    χ / (W * (dd / T)) * (W₁ * g * dd * u₁ + W * g₁ * dd * u₁ + W * g * d₁ * u₁ +
        W * g * dd * u₂) + dd / T * R = 0 ↔
      χ * (g * u₂ + ((W₁ * g + W * g₁) / W + g * d₁ / dd) * u₁) + dd * R / T ^ 2 = 0 := by
  have e : χ / (W * (dd / T)) * (W₁ * g * dd * u₁ + W * g₁ * dd * u₁ + W * g * d₁ * u₁ +
        W * g * dd * u₂) + dd / T * R =
      T * (χ * (g * u₂ + ((W₁ * g + W * g₁) / W + g * d₁ / dd) * u₁) + dd * R / T ^ 2) := by
    field_simp
    ring
  rw [e, mul_eq_zero, or_iff_right hT.ne']

/-- The flux identity behind `steady_iff`: `n Φ′(T) T′ = d u′` for `n = d/T`, `u′ = U′(T) T′`. -/
theorem flux_eq {T T₁ dd : ℝ} (hT : 0 < T) :
    dd / T * ((1 / 10 + T ^ 2 / 100) * T₁) = dd * ((1 / 10 + T ^ 2 / 100) / T * T₁) := by
  field_simp

/-! ### Rate arithmetic -/

theorem decay_rate : (0.00085 : ℝ) < 0.635 * 0.1 * 0.015 / 1.1 := by norm_num

theorem energy_rate : (0.0017 : ℝ) < 2 * (0.635 * 0.015 / (5 * 1.1)) := by norm_num

/-! ### Similarity -/

open PlasmaLean.Fields

/-- **Lorentz orbits under `x′ = r x`.** If `ẋ = u`, `u̇ = (q/m) u × B(x)` then `y(t) = r x(t/r)`
with velocity `w(t) = u(t/r)` solves the same equations in the field `B′(y) = B(y/r)/r`. -/
theorem lorentz_scaling {B : Space → Space} {x u : ℝ → Space} {qm r : ℝ} (hr : 0 < r)
    (hx : ∀ t, HasDerivAt x (u t) t) (hu : ∀ t, HasDerivAt u (qm • cross (u t) (B (x t))) t)
    (t : ℝ) :
    HasDerivAt (fun s => r • x (s / r)) (u (t / r)) t ∧
      HasDerivAt (fun s => u (s / r))
        (qm • cross (u (t / r)) (r⁻¹ • B (r⁻¹ • (r • x (t / r))))) t := by
  have hs : HasDerivAt (fun s : ℝ => s / r) r⁻¹ t := by
    simpa using (hasDerivAt_id t).div_const r
  constructor
  · refine (((hx (t / r)).scomp t hs).const_smul r).congr_deriv ?_
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  · refine ((hu (t / r)).scomp t hs).congr_deriv ?_
    have hc : ∀ (a : ℝ) (v w : Space), cross v (a • w) = a • cross v w := fun a v w => by
      simp only [cross, WithLp.ofLp_smul, map_smul, WithLp.toLp_smul]
    rw [smul_smul r⁻¹ r, inv_mul_cancel₀ hr.ne', one_smul, hc, smul_smul, mul_comm, smul_smul]

/-- The pressure `p′(y) = p(y/r)/r²` has gradient `r⁻³ ∇p` at `y = r x`. -/
theorem pressure_gradient_scaling {p : Space → ℝ} {g x : Space} {r : ℝ} (hr : 0 < r)
    (hp : HasGradientAt p g x) :
    HasGradientAt (fun y => (r ^ 2)⁻¹ * p (r⁻¹ • y)) ((r ^ 3)⁻¹ • g) (r • x) := by
  rw [hasGradientAt_iff_hasFDerivAt] at hp ⊢
  have hl : HasFDerivAt (fun y : Space => r⁻¹ • y) (r⁻¹ • ContinuousLinearMap.id ℝ Space)
      (r • x) := (hasFDerivAt_id _).const_smul r⁻¹
  have hx : r⁻¹ • (r • x) = x := by rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  rw [← hx] at hp
  have := (hp.comp (r • x) hl).const_mul (r ^ 2)⁻¹
  refine this.congr_fderiv ?_
  ext v
  simp only [map_smul, InnerProductSpace.toDual_apply_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_eq_mul, smul_apply]
  field_simp

/-- **Force balance is preserved**: `J′ × B′ = r⁻³ J × B` and `∇′p′ = r⁻³ ∇p`. -/
theorem force_balance_scaling {J B g : Space} {r : ℝ} (hr : 0 < r) (h : cross J B = g) :
    cross ((r ^ 2)⁻¹ • J) (r⁻¹ • B) = (r ^ 3)⁻¹ • g := by
  rw [← h]
  simp only [cross, WithLp.ofLp_smul, map_smul, LinearMap.smul_apply, smul_smul]
  rw [← WithLp.toLp_smul]
  congr 2
  field_simp

/-- **The heat equation is preserved** with `n′ = n/r²`, `g′ = g/r²`, the divergence term
scaling by `r⁻⁴` and time by `r²`. -/
theorem heat_scaling {χ W n X R Tt r : ℝ} (hr : 0 < r) (hW : W ≠ 0) (hn : n ≠ 0)
    (h : Tt = χ / (W * n) * X + n * R) :
    Tt / r ^ 2 = χ / (W * (n / r ^ 2)) * (X / r ^ 4) + n / r ^ 2 * R := by
  rw [h]; field_simp

/-- Fusion power `∝ n² V` scales by `1/r`. -/
theorem power_scaling {n V r : ℝ} (hr : 0 < r) : (n / r ^ 2) ^ 2 * (r ^ 3 * V) = n ^ 2 * V / r := by
  field_simp

/-! ### The current obstruction -/

/-- The zero-offset Solov'ev poloidal flux `Ψ = (A/L²)(R² z²/2 + (R² − L²)²/4)`
(`A/L²` times `Solovev.psiT L` in meridian coordinates). -/
def Ψ (A L R z : ℝ) : ℝ := A / L ^ 2 * (R ^ 2 * z ^ 2 / 2 + (R ^ 2 - L ^ 2) ^ 2 / 4)

/-- **`Δ*Ψ = 3AR²/L²`**, with `Δ*Ψ = R ∂_R (R⁻¹ ∂_R Ψ) + ∂_z² Ψ`. -/
theorem gradShafranov (A L R z : ℝ) (hR : R ≠ 0) :
    R * deriv (fun R' => R'⁻¹ * deriv (fun R'' => Ψ A L R'' z) R') R +
      deriv (fun z' => deriv (fun z'' => Ψ A L R z'') z') z = 3 * A * R ^ 2 / L ^ 2 := by
  have dR : ∀ R', deriv (fun R'' => Ψ A L R'' z) R' =
      A / L ^ 2 * (R' * z ^ 2 + R' * (R' ^ 2 - L ^ 2)) := by
    intro R'
    have h := ((((hasDerivAt_pow 2 R').mul_const (z ^ 2)).div_const 2).add
      ((((hasDerivAt_pow 2 R').sub_const (L ^ 2)).pow 2).div_const 4)).const_mul (A / L ^ 2)
    have h' : HasDerivAt (fun R'' => A / L ^ 2 * (R'' ^ 2 * z ^ 2 / 2 +
        (R'' ^ 2 - L ^ 2) ^ 2 / 4)) _ R' := h
    change deriv (fun R'' => A / L ^ 2 * (R'' ^ 2 * z ^ 2 / 2 + (R'' ^ 2 - L ^ 2) ^ 2 / 4)) R' = _
    rw [h'.deriv]
    push_cast
    ring
  have dz : ∀ z', deriv (fun z'' => Ψ A L R z'') z' = A / L ^ 2 * (R ^ 2 * z') := by
    intro z'
    have h := ((((hasDerivAt_pow 2 z').const_mul (R ^ 2)).div_const 2).add_const
      ((R ^ 2 - L ^ 2) ^ 2 / 4)).const_mul (A / L ^ 2)
    have e : (fun z'' => Ψ A L R z'') =
        fun z'' => A / L ^ 2 * (R ^ 2 * z'' ^ 2 / 2 + (R ^ 2 - L ^ 2) ^ 2 / 4) := by
      funext z''; simp only [Ψ]
    rw [e, h.deriv]
    push_cast
    ring
  simp only [dR, dz]
  have e : (fun R' : ℝ => R'⁻¹ * (A / L ^ 2 * (R' * z ^ 2 + R' * (R' ^ 2 - L ^ 2)))) =ᶠ[nhds R]
      fun R' => A / L ^ 2 * (z ^ 2 + R' ^ 2 - L ^ 2) := by
    filter_upwards [isOpen_ne.mem_nhds hR] with R' hR'
    field_simp
    ring
  rw [e.deriv_eq]
  have h1 : HasDerivAt (fun R' : ℝ => A / L ^ 2 * (z ^ 2 + R' ^ 2 - L ^ 2))
      (A / L ^ 2 * (2 * R)) R := by
    have h := ((((hasDerivAt_pow 2 R).const_add (z ^ 2)).sub_const (L ^ 2)).const_mul
      (A / L ^ 2))
    convert h using 1
    norm_num
  have h2 : HasDerivAt (fun z' : ℝ => A / L ^ 2 * (R ^ 2 * z')) (A / L ^ 2 * R ^ 2) z := by
    simpa using ((hasDerivAt_id z).const_mul (R ^ 2)).const_mul (A / L ^ 2)
  rw [h1.deriv, h2.deriv]
  field_simp
  ring

/-- **Total toroidal current.** With `μ₀ R J_φ = −Δ*Ψ`, `J_φ = −3AR/(μ₀L²)`. Integrating over
a meridian section `S` (in `R > 0`, so `∫_S R ≥ 0`) whose volume of revolution is
`V = 2π ∫_S R` (Pappus) gives `|I| = 3|A|V/(2πμ₀L²)`. -/
theorem current_eq {S : Set (ℝ × ℝ)} {A L μ V : ℝ} (hμ : 0 < μ) (hL : L ≠ 0)
    (hS : 0 ≤ ∫ p in S, p.1) (hV : V = 2 * π * ∫ p in S, p.1) :
    |∫ p in S, -(3 * A * p.1 / (μ * L ^ 2))| = 3 * |A| * V / (2 * π * μ * L ^ 2) := by
  have e : (fun p : ℝ × ℝ => -(3 * A * p.1 / (μ * L ^ 2))) =
      fun p => (-(3 * A / (μ * L ^ 2))) * p.1 := by
    funext p; ring
  have hμL : (0 : ℝ) < μ * L ^ 2 := by positivity
  rw [e, integral_const_mul, hV, abs_mul, abs_neg, abs_div, abs_mul, abs_of_pos hμL,
    abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_nonneg hS]
  have hπ : (0 : ℝ) < π := pi_pos
  field_simp

/-- At `L = 10`, `A = 7/4` and `V ≥ 1599` m³ the current exceeds 10.6 MA. -/
theorem current_ref_gt {V : ℝ} (hV : 1599 ≤ V) :
    10.6e6 < 3 * |(7 / 4 : ℝ)| * V / (2 * π * mu0 * 10 ^ 2) := by
  have hπ := pi_lt_d4
  have hπ0 := pi_pos
  rw [lt_div_iff₀ (by simp only [mu0]; positivity)]
  simp only [mu0, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 4)]
  nlinarith

/-- `x³ ≥ 1.599² V` for `x = V/L²` when `V ≥ 1.599 L³`. -/
theorem ratio_cube {V L : ℝ} (hL : 0 < L) (hV : 1.599 * L ^ 3 ≤ V) :
    1.599 ^ 2 * V ≤ (V / L ^ 2) ^ 3 := by
  have hV0 : 0 < V := lt_of_lt_of_le (by positivity) hV
  rw [div_pow, le_div_iff₀ (by positivity)]
  have h1 : (1.599 * L ^ 3) ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ (by positivity) hV 2
  calc 1.599 ^ 2 * V * (L ^ 2) ^ 3 = V * (1.599 * L ^ 3) ^ 2 := by ring
    _ ≤ V * V ^ 2 := by gcongr
    _ = V ^ 3 := by ring

/-- **Conservative bound.** If 100 m³ meet the floors (`|A| ≥ 1.53` T, `V ≥ 100`) with
`V ≥ 1.599 L³`, the current exceeds 3.68 MA. -/
theorem current_conservative_gt {A V L : ℝ} (hL : 0 < L) (hA : 1.53 ≤ |A|) (hV100 : 100 ≤ V)
    (hV : 1.599 * L ^ 3 ≤ V) : 3.68e6 < 3 * |A| * V / (2 * π * mu0 * L ^ 2) := by
  set x := V / L ^ 2 with hx
  have hx0 : 0 < x := by positivity
  have hx3 : 1.599 ^ 2 * 100 ≤ x ^ 3 :=
    le_trans (by nlinarith) (ratio_cube hL hV)
  have hx6 : (6.34 : ℝ) ≤ x := by
    by_contra h
    push Not at h
    have : x ^ 3 < 6.34 ^ 3 := pow_lt_pow_left₀ h hx0.le (by norm_num)
    nlinarith
  have e : 3 * |A| * V / (2 * π * mu0 * L ^ 2) = 3 * |A| * x / (2 * π * mu0) := by
    rw [hx]; field_simp
  rw [e, lt_div_iff₀ (by simp only [mu0]; positivity)]
  have hπ := pi_lt_d4
  simp only [mu0]
  nlinarith [mul_le_mul hA hx6 (by norm_num) (abs_nonneg A)]

/-- From the pressure floor: `|A| > 1.53` when `3A²/(16μ₀) ≥ P`. -/
theorem A_gt {A : ℝ} (h : P ≤ 3 * A ^ 2 / (16 * mu0)) : 1.53 < |A| := by
  have hP := P_gt
  rw [le_div_iff₀ (by simp only [mu0]; positivity)] at h
  have : (1.53 : ℝ) ^ 2 < |A| ^ 2 := by
    rw [sq_abs]; simp only [mu0] at h; nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (abs_nonneg A) this

/-- **The minimiser.** `q² (1 − 11q/12)³ ≤ (24/55)² (3/5)³` on `0 ≤ q ≤ 12/11`, so
`q^{−1/3}(1 − 11q/12)^{−1/2}` is minimized at `q = 24/55`. -/
theorem minimiser {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 12 / 11) :
    q ^ 2 * (1 - 11 * q / 12) ^ 3 ≤ (24 / 55) ^ 2 * (3 / 5) ^ 3 := by
  have hc : 0 ≤ 166375 * q ^ 3 - 399300 * q ^ 2 + 213840 * q + 46656 := by
    nlinarith [mul_nonneg h0 (sq_nonneg (q - 6 / 5)), sq_nonneg q, mul_nonneg h0 h0,
      mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.mpr h1)]
  have e : (24 / 55 : ℝ) ^ 2 * (3 / 5) ^ 3 - q ^ 2 * (1 - 11 * q / 12) ^ 3 =
      (55 * q - 24) ^ 2 * (166375 * q ^ 3 - 399300 * q ^ 2 + 213840 * q + 46656) /
        653400000 := by ring
  nlinarith [mul_nonneg (sq_nonneg (55 * q - 24)) hc]

/-- The hot set lies in `s ≤ q` with `q = (12/11)(1 − P/p₀)`: a pressure `C d(s) ≥ P` forces
`s ≤ (12/11)(1 − P/p₀)`. -/
theorem hot_le {s : ℝ} (h : P ≤ C * d s) : s ≤ 12 / 11 * (1 - P / p0) := by
  have hp : 0 < p0 := by simp only [p0, mu0]; norm_num
  have hC : 0 < C := by simp only [C]; norm_num
  have e : C * d s = p0 * (1 - 11 * s / 12) := by rw [d]; field_simp
  rw [e] at h
  have : P / p0 ≤ 1 - 11 * s / 12 := by rw [div_le_iff₀ hp]; linarith
  linarith

/-- **Sharp bound for the whole zero-offset family.** Suppose the hot set lies in `s ≤ q`
(`0 < q ≤ 1`), so `V ≥ 100/q` and `p₀ (1 − 11q/12) ≥ P`; the zero-offset family has
`p₀ = 3A²/(16μ₀)` and `V ≥ 1.599 L³`. Then the current exceeds 6.29 MA. -/
theorem current_sharp_gt {A V L q pc : ℝ} (hL : 0 < L) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hVq : 100 / q ≤ V) (hV : 1.599 * L ^ 3 ≤ V) (hpc : pc = 3 * A ^ 2 / (16 * mu0))
    (hfloor : P ≤ pc * (1 - 11 * q / 12)) :
    6.29e6 < 3 * |A| * V / (2 * π * mu0 * L ^ 2) := by
  set x := V / L ^ 2 with hx
  set s := 1 - 11 * q / 12 with hs
  have hs0 : 0 < s := by rw [hs]; linarith
  have hV0 : 0 < V := lt_of_lt_of_le (by positivity) hV
  have hx0 : 0 < x := by positivity
  have hmu : 0 < mu0 := by simp only [mu0]; norm_num
  -- the three inputs
  have hxq : 1.599 ^ 2 * 100 ≤ x ^ 3 * q := by
    have h1 := ratio_cube hL hV
    have h2 : 100 ≤ V * q := by rwa [div_le_iff₀ hq0] at hVq
    nlinarith
  have hA : 16 * mu0 * P / 3 ≤ A ^ 2 * s := by
    rw [hpc] at hfloor
    rw [div_le_iff₀ (by norm_num)]
    have : 3 * A ^ 2 / (16 * mu0) * s * (16 * mu0) = 3 * A ^ 2 * s := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right hfloor (by positivity : (0 : ℝ) ≤ 16 * mu0)]
  have hg : q ^ 2 * s ^ 3 ≤ (24 / 55) ^ 2 * (3 / 5) ^ 3 := minimiser hq0.le (by linarith)
  have hgpos : 0 < q ^ 2 * s ^ 3 := by positivity
  -- `A⁶ x⁶ ≥ K₀ := (16 μ₀ P/3)³ (1.599² · 100)² / g*`
  have hP0 : 0 < 16 * mu0 * P / 3 := by have := P_gt; positivity
  have key : (16 * mu0 * P / 3) ^ 3 * (1.599 ^ 2 * 100) ^ 2 / ((24 / 55) ^ 2 * (3 / 5) ^ 3) ≤
      (A ^ 2) ^ 3 * (x ^ 3) ^ 2 := by
    have h1 : (16 * mu0 * P / 3) ^ 3 * (1.599 ^ 2 * 100) ^ 2 ≤
        (A ^ 2 * s) ^ 3 * (x ^ 3 * q) ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ hP0.le hA 3) (pow_le_pow_left₀ (by norm_num) hxq 2)
        (by positivity) (by positivity)
    have e : (A ^ 2 * s) ^ 3 * (x ^ 3 * q) ^ 2 = (A ^ 2) ^ 3 * (x ^ 3) ^ 2 * (q ^ 2 * s ^ 3) := by
      ring
    rw [div_le_iff₀ (by norm_num)]
    calc (16 * mu0 * P / 3) ^ 3 * (1.599 ^ 2 * 100) ^ 2
        ≤ (A ^ 2) ^ 3 * (x ^ 3) ^ 2 * (q ^ 2 * s ^ 3) := e ▸ h1
      _ ≤ (A ^ 2) ^ 3 * (x ^ 3) ^ 2 * ((24 / 55) ^ 2 * (3 / 5) ^ 3) := by gcongr
  -- the sixth power of the current
  set I := 3 * |A| * x / (2 * π * mu0) with hI
  have e : 3 * |A| * V / (2 * π * mu0 * L ^ 2) = I := by rw [hI, hx]; field_simp
  rw [e]
  have hI0 : 0 ≤ I := by positivity
  have hI6 : I ^ 6 = 729 * ((A ^ 2) ^ 3 * (x ^ 3) ^ 2) / (64 * π ^ 6 * mu0 ^ 6) := by
    rw [hI, div_pow, mul_pow, mul_pow, show |A| ^ 6 = (|A| ^ 2) ^ 3 by ring, sq_abs]
    ring
  have hπ := pi_lt_d4
  have hπ0 := pi_pos
  have hπ6 : π ^ 6 < 3.1416 ^ 6 := pow_lt_pow_left₀ hπ hπ0.le (by norm_num)
  have big : (6.29e6 : ℝ) ^ 6 < I ^ 6 := by
    rw [hI6, lt_div_iff₀ (by positivity)]
    calc (6.29e6 : ℝ) ^ 6 * (64 * π ^ 6 * mu0 ^ 6)
        < 729 * ((16 * mu0 * P / 3) ^ 3 * (1.599 ^ 2 * 100) ^ 2 /
            ((24 / 55) ^ 2 * (3 / 5) ^ 3)) := by
          have : (6.29e6 : ℝ) ^ 6 * (64 * 3.1416 ^ 6 * mu0 ^ 6) <
              729 * ((16 * mu0 * P / 3) ^ 3 * (1.599 ^ 2 * 100) ^ 2 /
                ((24 / 55) ^ 2 * (3 / 5) ^ 3)) := by
            simp only [mu0, P, C]; norm_num
          refine lt_of_le_of_lt ?_ this
          gcongr
      _ ≤ 729 * ((A ^ 2) ^ 3 * (x ^ 3) ^ 2) := by gcongr
  exact lt_of_pow_lt_pow_left₀ 6 hI0 big

end PlasmaLean.Design.PressureEqualityQ10
