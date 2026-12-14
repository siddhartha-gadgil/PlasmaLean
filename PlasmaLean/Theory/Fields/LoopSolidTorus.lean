/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.LoopAsymptotics

/-!
# The small solid torus around the circular loop (paper, Example [loop])

* `inner_loopField_rotGen`: the field of the loop has no toroidal component, `⟪B, K⟫ = 0` off
  the wire;
* `fieldLine_mem_halfPlane`: for any field `B` with `⟪B, K⟫ = 0`, a field line off the axis
  that starts in the half-plane `φ = φ₀` stays in it;
* `loopFieldLine`: a field line of the loop stays in its meridian half-plane, on the level set
  of the flux `P` through its starting point, so it does not twist;
* `wireFlux_deriv_neg`, `wireFlux_strictAntiOn`: near the wire `P` is strictly decreasing in
  `ρ`, uniformly in `θ` and `φ` (for `μ₀ I > 0`);
* `wireFlux_level`: each large enough level of `P` meets every ray `θ = const` of every
  meridian half-plane in exactly one point with `ρ < ρ₀`, and the radius `ρ_*(θ)` is continuous
  and `2π`-periodic in `θ`. So in each half-plane this level set is the closed curve
  `ρ = ρ_*(θ)` around the wire, and by `loopFieldLine` a field line starting on it stays on it
  (while it stays in the tube): the field lines in `P > P_*` lie on the `θ`-circles at fixed
  `(P, φ)`, with no twist.
-/

open scoped RealInnerProductSpace
open Set MeasureTheory Filter Real Topology Metric

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.Loop

open PlasmaLean.Geometry PlasmaLean.Contract

variable {μ₀ I a z₀ : ℝ}

/-! ## No toroidal field -/

/-- The integrand of `⟪B, K⟫` at `x = (R cos φ, R sin φ, z)`, in the shifted angle `s = t − φ`. -/
def torIntegrand (a z₀ R z s : ℝ) : ℝ :=
  a * R * (z - z₀) * sin s / √(R ^ 2 + a ^ 2 + (z - z₀) ^ 2 - 2 * a * R * cos s) ^ 3

theorem torIntegrand_neg (a z₀ R z s : ℝ) :
    torIntegrand a z₀ R z (-s) = -torIntegrand a z₀ R z s := by
  simp only [torIntegrand, sin_neg, cos_neg]
  ring

theorem torIntegrand_periodic (a z₀ R z : ℝ) :
    Function.Periodic (torIntegrand a z₀ R z) (2 * π) := fun s => by
  simp only [torIntegrand, sin_add_two_pi, cos_add_two_pi]

/-- `∫_{−π}^{π}` of an odd function vanishes. -/
theorem integral_odd_eq_zero {f : ℝ → ℝ} (hf : ∀ s, f (-s) = -f s) :
    ∫ s in (-π)..π, f s = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -π) (b := π) f
  rw [neg_neg] at h
  simp only [hf, intervalIntegral.integral_neg] at h
  linarith

theorem inner_loopField_rotGen_cyl {R φ z : ℝ} (hx : OffWire a z₀ (cylPoint R φ z)) :
    ⟪loopField μ₀ I a z₀ (cylPoint R φ z), rotGen (cylPoint R φ z)⟫ = 0 := by
  have hpt : ∀ t, ⟪rotGen (cylPoint R φ z),
      cross (circularTangent a t) (inverseCube (cylPoint R φ z - circularCoil a z₀ t))⟫ =
        torIntegrand a z₀ R z (t - φ) := by
    intro t
    rw [inverseCube, norm_cylPoint_sub, torIntegrand]
    simp [rotGen, cross, cross_apply, PiLp.inner_apply, Fin.sum_univ_three, cylPoint,
      circularTangent, circularCoil, sin_sub]
    ring
  rw [loopField_eq, real_inner_smul_left, real_inner_comm,
    ← innerSL_apply_apply (𝕜 := ℝ) (rotGen (cylPoint R φ z)),
    ← ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℝ (rotGen (cylPoint R φ z)))
      ((continuous_field_integrand hx).intervalIntegrable _ _)]
  simp only [innerSL_apply_apply, hpt]
  rw [intervalIntegral.integral_comp_sub_right, show (0 : ℝ) - φ = -φ by ring,
    show 2 * π - φ = -φ + 2 * π by ring,
    (torIntegrand_periodic a z₀ R z).intervalIntegral_add_eq (-φ) (-π),
    show -π + 2 * π = π by ring, integral_odd_eq_zero (torIntegrand_neg a z₀ R z), mul_zero]

/-- Every point is `(R cos φ, R sin φ, z)` for some `R ≥ 0` and `φ`. -/
theorem exists_cylPoint (x : Space) : ∃ R φ, 0 ≤ R ∧ x = cylPoint R φ (x 2) := by
  set w : ℂ := ⟨x 0, x 1⟩
  refine ⟨‖w‖, Complex.arg w, norm_nonneg _, ?_⟩
  have h0 := Complex.norm_mul_cos_arg w
  have h1 := Complex.norm_mul_sin_arg w
  refine space_ext ?_ ?_ ?_ <;> simp [cylPoint, h0, h1, w]

/-- **No toroidal field** (paper, Example [loop]): `⟪B, K⟫ = 0` off the wire. -/
theorem inner_loopField_rotGen {x : Space} (hx : OffWire a z₀ x) :
    ⟪loopField μ₀ I a z₀ x, rotGen x⟫ = 0 := by
  obtain ⟨R, φ, -, hxR⟩ := exists_cylPoint x
  rw [hxR] at hx ⊢
  exact inner_loopField_rotGen_cyl hx

/-! ## Field lines without toroidal field stay in a meridian half-plane -/

/-- The unit vector `(−sin φ, cos φ, 0)` normal to the meridian plane `φ`. -/
def meridianNormal (φ : ℝ) : Space := WithLp.toLp 2 ![-sin φ, cos φ, 0]

theorem inner_rotGen_meridian (b x : Space) (φ : ℝ) :
    ⟪b, meridianNormal φ⟫ * ⟪x, cylPoint 1 φ 0⟫ - ⟪b, cylPoint 1 φ 0⟫ * ⟪x, meridianNormal φ⟫ =
      ⟪b, rotGen x⟫ := by
  simp [rotGen, cross, cross_apply, PiLp.inner_apply, Fin.sum_univ_three, cylPoint,
    meridianNormal]
  linear_combination (b 1 * x 0 - b 0 * x 1) * sin_sq_add_cos_sq φ

theorem sq_add_sq_meridian (x : Space) (φ : ℝ) :
    ⟪x, cylPoint 1 φ 0⟫ ^ 2 + ⟪x, meridianNormal φ⟫ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, cylPoint, meridianNormal]
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * sin_sq_add_cos_sq φ

theorem eq_cylPoint_of_meridian {x : Space} {φ : ℝ} (h : ⟪x, meridianNormal φ⟫ = 0) :
    x = cylPoint ⟪x, cylPoint 1 φ 0⟫ φ (x 2) := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, meridianNormal] at h
  refine space_ext ?_ ?_ ?_ <;> simp [PiLp.inner_apply, Fin.sum_univ_three, cylPoint]
  · linear_combination (-sin φ) * h - x 0 * sin_sq_add_cos_sq φ
  · linear_combination cos φ * h - x 1 * sin_sq_add_cos_sq φ

/-- **Field lines of a field without toroidal component stay in a meridian half-plane.** If
`γ' = B(γ)` on `[0, T]`, `⟪B, K⟫ = 0` along `γ`, `γ` stays off the axis and starts at
`(R₀ cos φ₀, R₀ sin φ₀, z₁)` with `R₀ > 0`, then `γ t = (R cos φ₀, R sin φ₀, z)` with `R > 0`
throughout. The proof: `g / √(g² + h²)` has derivative `h (g' h − g h') / (g² + h²)^{3/2} =
h ⟪B, K⟫ / (g² + h²)^{3/2} = 0`, where `h = ⟪γ, (cos φ₀, sin φ₀, 0)⟫` and
`g = ⟪γ, (−sin φ₀, cos φ₀, 0)⟫`; then `h` never vanishes, so keeps its sign. -/
theorem fieldLine_mem_halfPlane {B : Space → Space} {γ : ℝ → Space} {T φ₀ R₀ z₁ : ℝ}
    (hγ : ∀ t ∈ Icc 0 T, HasDerivAt γ (B (γ t)) t)
    (hBK : ∀ t ∈ Icc 0 T, ⟪B (γ t), rotGen (γ t)⟫ = 0)
    (hax : ∀ t ∈ Icc 0 T, 0 < γ t 0 ^ 2 + γ t 1 ^ 2)
    (hR₀ : 0 < R₀) (h0 : γ 0 = cylPoint R₀ φ₀ z₁) :
    ∀ t ∈ Icc 0 T, 0 < ⟪γ t, cylPoint 1 φ₀ 0⟫ ∧
      γ t = cylPoint ⟪γ t, cylPoint 1 φ₀ 0⟫ φ₀ (γ t 2) := by
  set m := cylPoint 1 φ₀ 0
  set n := meridianNormal φ₀
  set h : ℝ → ℝ := fun t => ⟪γ t, m⟫
  set g : ℝ → ℝ := fun t => ⟪γ t, n⟫
  set S : ℝ → ℝ := fun t => g t ^ 2 + h t ^ 2
  have hS : ∀ t ∈ Icc 0 T, 0 < S t := fun t ht => by
    have := sq_add_sq_meridian (γ t) φ₀
    simp only [S, g, h]
    linarith [hax t ht]
  have hh : ∀ t ∈ Icc 0 T, HasDerivAt h ⟪B (γ t), m⟫ t := fun t ht => by
    simpa using (hγ t ht).inner ℝ (hasDerivAt_const t m)
  have hg : ∀ t ∈ Icc 0 T, HasDerivAt g ⟪B (γ t), n⟫ t := fun t ht => by
    simpa using (hγ t ht).inner ℝ (hasDerivAt_const t n)
  -- `E = g / √S` is constant
  set E : ℝ → ℝ := fun t => g t / √(S t)
  have hE : ∀ t ∈ Icc 0 T, HasDerivAt E 0 t := by
    intro t ht
    have hSd : HasDerivAt S (2 * g t * ⟪B (γ t), n⟫ + 2 * h t * ⟪B (γ t), m⟫) t := by
      have := ((hg t ht).pow 2).add ((hh t ht).pow 2)
      refine this.congr_deriv ?_
      simp only [Nat.cast_ofNat]
      ring
    have hsq := hSd.sqrt (hS t ht).ne'
    have hdiv := (hg t ht).div hsq (sqrt_pos.mpr (hS t ht)).ne'
    refine hdiv.congr_deriv ?_
    have hid := inner_rotGen_meridian (B (γ t)) (γ t) φ₀
    rw [hBK t ht] at hid
    have hsS : √(S t) ^ 2 = S t := sq_sqrt (hS t ht).le
    have hpos : 0 < √(S t) := sqrt_pos.mpr (hS t ht)
    field_simp
    rw [hsS, mul_zero]
    change ⟪B (γ t), n⟫ * (g t ^ 2 + h t ^ 2) - g t * (⟪B (γ t), n⟫ * g t +
      h t * ⟪B (γ t), m⟫) = 0
    linear_combination h t * hid
  have hEc : ContinuousOn E (Icc 0 T) := fun t ht => (hE t ht).continuousAt.continuousWithinAt
  have hEconst := constant_of_has_deriv_right_zero hEc fun t ht =>
    (hE t (Ico_subset_Icc_self ht)).hasDerivWithinAt
  have hg0 : g 0 = 0 := by
    simp [g, n, h0, cylPoint, meridianNormal, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  have hgz : ∀ t ∈ Icc 0 T, g t = 0 := by
    intro t ht
    have := hEconst t ht
    simp only [E, hg0, zero_div] at this
    rcases div_eq_zero_iff.mp this with h' | h'
    · exact h'
    · exact absurd h' (sqrt_pos.mpr (hS t ht)).ne'
  have hhne : ∀ t ∈ Icc 0 T, h t ≠ 0 := by
    intro t ht h'
    have := hS t ht
    simp only [S, hgz t ht, h'] at this
    norm_num at this
  have hh0 : 0 < h 0 := by
    simp only [h, m, h0, cylPoint, PiLp.inner_apply, Fin.sum_univ_three]
    simp
    nlinarith [sin_sq_add_cos_sq φ₀]
  have hhc : ContinuousOn h (Icc 0 T) := fun t ht => (hh t ht).continuousAt.continuousWithinAt
  intro t ht
  refine ⟨?_, eq_cylPoint_of_meridian (hgz t ht)⟩
  by_contra hneg
  push Not at hneg
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht.1 (hhc.mono hsub) ⟨hneg, hh0.le⟩
  exact hhne s (hsub hs) hs0

theorem inner_cross_right_self' (u v : Space) : ⟪cross u v, v⟫ = 0 := by
  simp [cross, cross_apply, PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- **Field lines of the loop do not twist** (paper, Example [loop]). A field line of the loop
that stays off the wire and off the axis and starts at `(R₀ cos φ₀, R₀ sin φ₀, z₁)`, `R₀ > 0`,
stays in the meridian half-plane `φ = φ₀` and on the level set of the flux `P` through its
starting point. -/
theorem loopFieldLine {γ : ℝ → Space} {T φ₀ R₀ z₁ : ℝ}
    (hγ : ∀ t ∈ Icc 0 T, HasDerivAt γ (loopField μ₀ I a z₀ (γ t)) t)
    (hoff : ∀ t ∈ Icc 0 T, OffWire a z₀ (γ t))
    (hax : ∀ t ∈ Icc 0 T, 0 < γ t 0 ^ 2 + γ t 1 ^ 2)
    (hR₀ : 0 < R₀) (h0 : γ 0 = cylPoint R₀ φ₀ z₁) :
    ∀ t ∈ Icc 0 T, 0 < ⟪γ t, cylPoint 1 φ₀ 0⟫ ∧
      γ t = cylPoint ⟪γ t, cylPoint 1 φ₀ 0⟫ φ₀ (γ t 2) ∧
      loopFlux μ₀ I a z₀ (γ t) = loopFlux μ₀ I a z₀ (cylPoint R₀ φ₀ z₁) := by
  have hhalf := fieldLine_mem_halfPlane hγ (fun t ht => inner_loopField_rotGen (hoff t ht))
    hax hR₀ h0
  have hd : ∀ t ∈ Icc 0 T, HasDerivAt (fun s => loopFlux μ₀ I a z₀ (γ s)) 0 t := by
    intro t ht
    have := (hasFDerivAt_loopFlux (μ₀ := μ₀) (I := I) (hoff t ht)).differentiableAt
      |>.hasFDerivAt.comp_hasDerivAt t (hγ t ht)
    refine this.congr_deriv ?_
    rw [fderiv_apply_eq_inner', gradient_loopFlux (hoff t ht), inner_cross_right_self']
  have hc := constant_of_has_deriv_right_zero
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt
  intro t ht
  obtain ⟨h1, h2⟩ := hhalf t ht
  exact ⟨h1, h2, by rw [hc t ht, h0]⟩

/-! ## The flux is monotone near the wire -/

/-- The flux at distance `r` from the wire, angle `θ` round it, in the half-plane `φ`. -/
def wireFlux (μ₀ I a z₀ θ φ r : ℝ) : ℝ :=
  loopFlux μ₀ I a z₀ (cylPoint (a + r * cos θ) φ (z₀ + r * sin θ))

/-- `x |log x| < 2 √x` on `(0, 1]`. -/
theorem mul_abs_log_lt {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) : x * |log x| < 2 * √x := by
  have h := abs_log_mul_self_rpow_lt x (1 / 2) hx hx1 (by norm_num)
  rw [← sqrt_eq_rpow, abs_mul, abs_of_nonneg (sqrt_nonneg x)] at h
  have hs := sq_sqrt hx.le
  have hs0 := sqrt_pos.mpr hx
  have : x * |log x| = √x * (|log x| * √x) := by nth_rewrite 1 [← hs]; ring
  rw [this]
  nlinarith

/-- **`∂P/∂ρ < 0` near the wire** (paper, Example [loop]), uniformly in `θ` and `φ`, when
`μ₀ I > 0`. -/
theorem wireFlux_deriv_neg (ha : 0 < a) (hk : 0 < μ₀ * I) (z₀ : ℝ) :
    ∃ ρ₀, 0 < ρ₀ ∧ ρ₀ ≤ a / 2 ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ θ φ,
      ∃ P', HasDerivAt (wireFlux μ₀ I a z₀ θ φ) P' ρ ∧ P' < 0 := by
  obtain ⟨C, hC⟩ := loopFlux_deriv_asymptotic ha μ₀ I z₀
  set k := μ₀ * I * a / (2 * π) with hkdef
  have hk0 : 0 < k := by positivity
  set D := |C| + 1
  have hD : 0 < D := by positivity
  set δ := k / (3 * a * D)
  have hδ : 0 < δ := by positivity
  refine ⟨a * min (1 / 2) (δ ^ 2 / 4), by positivity, ?_, fun ρ hρ hρ0 θ φ => ?_⟩
  · have := min_le_left (1 / 2 : ℝ) (δ ^ 2 / 4)
    nlinarith
  set x := ρ / a with hxdef
  have hx : 0 < x := by positivity
  have hxm : x ≤ min (1 / 2) (δ ^ 2 / 4) := by
    rw [hxdef, div_le_iff₀ ha]; linarith
  have hx1 : x ≤ 1 / 2 := hxm.trans (min_le_left _ _)
  have hxδ : x ≤ δ ^ 2 / 4 := hxm.trans (min_le_right _ _)
  have hρx : ρ = a * x := by rw [hxdef]; field_simp
  obtain ⟨P', hP', hb⟩ := hC ρ hρ (by rw [hρx]; nlinarith) θ φ
  refine ⟨P', hP', ?_⟩
  have hsx : √x ≤ δ / 2 := by
    rw [show δ / 2 = √((δ / 2) ^ 2) from (sqrt_sq (by positivity)).symm]
    exact sqrt_le_sqrt (by linarith)
  have hxs : x ≤ √x := by
    have := sq_sqrt hx.le
    have : √x ≤ 1 := by rw [sqrt_le_one]; linarith
    nlinarith [sqrt_nonneg x]
  have hlog := mul_abs_log_lt hx (by linarith)
  have hbound : a * x * (D * (1 + |log x|)) < k := by
    have h3 : a * x * (D * (1 + |log x|)) ≤ a * D * (3 * √x) := by
      have : x * (1 + |log x|) ≤ 3 * √x := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ a * D)]
    have h4 : a * D * (3 * √x) ≤ a * D * (3 * (δ / 2)) := by gcongr
    have h5 : a * D * (3 * (δ / 2)) = k / 2 := by
      simp only [δ]; field_simp
    linarith
  have hCD : C * (1 + |log (ρ / a)|) ≤ D * (1 + |log x|) := by
    rw [← hxdef]
    have : 0 ≤ 1 + |log x| := by positivity
    nlinarith [le_abs_self C]
  have hkρ : μ₀ * I * a / (2 * π * ρ) = k / ρ := by rw [hkdef]; field_simp
  rw [hkρ] at hb
  have hb' := (abs_le.mp (hb.trans hCD)).2
  have : D * (1 + |log x|) < k / ρ := by
    rw [lt_div_iff₀ hρ, hρx]; linarith
  linarith

/-- **`P` is strictly decreasing in `ρ` near the wire**, uniformly in `θ` and `φ`. -/
theorem wireFlux_strictAntiOn (ha : 0 < a) (hk : 0 < μ₀ * I) (z₀ : ℝ) :
    ∃ ρ₀, 0 < ρ₀ ∧ ρ₀ ≤ a / 2 ∧ ∀ θ φ, StrictAntiOn (wireFlux μ₀ I a z₀ θ φ) (Ioc 0 ρ₀) := by
  obtain ⟨ρ₀, hρ₀, hρa, h⟩ := wireFlux_deriv_neg ha hk z₀
  refine ⟨ρ₀, hρ₀, hρa, fun θ φ => strictAntiOn_of_deriv_neg (convex_Ioc 0 ρ₀) ?_ ?_⟩
  · intro r hr
    obtain ⟨P', hP', -⟩ := h r hr.1 hr.2 θ φ
    exact hP'.continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ioc] at hr
    obtain ⟨P', hP', hneg⟩ := h r hr.1 hr.2.le θ φ
    rw [hP'.deriv]
    exact hneg

theorem continuous_cylPoint_wire (φ : ℝ) :
    Continuous fun p : ℝ × ℝ => cylPoint (a + p.2 * cos p.1) φ (z₀ + p.2 * sin p.1) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · change Continuous fun p : ℝ × ℝ => (a + p.2 * cos p.1) * cos φ
    fun_prop
  · change Continuous fun p : ℝ × ℝ => (a + p.2 * cos p.1) * sin φ
    fun_prop
  · change Continuous fun p : ℝ × ℝ => z₀ + p.2 * sin p.1
    fun_prop

theorem continuousAt_wireFlux (ha : 0 < a) {θ r : ℝ} (hr : 0 < r) (hra : r < a) (φ : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => wireFlux μ₀ I a z₀ p.1 φ p.2) (θ, r) := by
  have hP := (hasFDerivAt_loopFlux (μ₀ := μ₀) (I := I)
    (offWire_near (z₀ := z₀) (θ := θ) (φ := φ) ha hr hra)).continuousAt
  exact ContinuousAt.comp (f := fun p : ℝ × ℝ => cylPoint (a + p.2 * cos p.1) φ
    (z₀ + p.2 * sin p.1)) hP (continuous_cylPoint_wire φ).continuousAt

theorem continuousAt_wireFlux_theta (ha : 0 < a) {θ r : ℝ} (hr : 0 < r) (hra : r < a)
    (φ : ℝ) : ContinuousAt (fun θ => wireFlux μ₀ I a z₀ θ φ r) θ :=
  (continuousAt_wireFlux ha hr hra φ).comp (f := fun θ => (θ, r)) (by fun_prop)

theorem continuousOn_wireFlux_r (ha : 0 < a) (θ φ : ℝ) :
    ContinuousOn (wireFlux μ₀ I a z₀ θ φ) (Ioo 0 a) := fun r hr =>
  ((continuousAt_wireFlux ha hr.1 hr.2 φ).comp (f := fun r => (θ, r))
    (by fun_prop)).continuousWithinAt

theorem wireFlux_add_two_pi (θ φ r : ℝ) :
    wireFlux μ₀ I a z₀ (θ + 2 * π) φ r = wireFlux μ₀ I a z₀ θ φ r := by
  simp only [wireFlux, cos_add_two_pi, sin_add_two_pi]

/-- **The level curves of the flux near the wire** (paper, Example [loop]). For `μ₀ I > 0`
there are `ρ₀ ∈ (0, a/2]` and `P₁` such that every level `P_* > P₁` meets each ray
`θ = const` of each meridian half-plane `φ = const` in exactly one point `ρ = ρ_*(θ)` with
`0 < ρ < ρ₀`, and `ρ_*` is continuous (and `2π`-periodic). So in each half-plane the level set
`P = P_*` inside the tube `ρ < ρ₀` is the closed curve `ρ = ρ_*(θ)` around the wire. -/
theorem wireFlux_level (ha : 0 < a) (hk : 0 < μ₀ * I) (z₀ : ℝ) :
    ∃ ρ₀, 0 < ρ₀ ∧ ρ₀ ≤ a / 2 ∧ (∀ θ φ, StrictAntiOn (wireFlux μ₀ I a z₀ θ φ) (Ioc 0 ρ₀)) ∧
      ∃ P₁, ∀ Ps, P₁ < Ps → ∀ φ, ∃ ρs : ℝ → ℝ, Continuous ρs ∧
        Function.Periodic ρs (2 * π) ∧ ∀ θ, ρs θ ∈ Ioo 0 ρ₀ ∧
          wireFlux μ₀ I a z₀ θ φ (ρs θ) = Ps ∧
          ∀ r ∈ Ioo 0 ρ₀, wireFlux μ₀ I a z₀ θ φ r = Ps → r = ρs θ := by
  obtain ⟨ρ₀, hρ₀, hρa, hanti⟩ := wireFlux_strictAntiOn ha hk z₀
  obtain ⟨C, hC⟩ := loopFlux_asymptotic ha μ₀ I z₀
  set k := μ₀ * I * a / (2 * π)
  have hk0 : 0 < k := by positivity
  have hρ₀a : ρ₀ < a := by linarith
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC ρ₀ hρ₀ hρa 0 0)
  refine ⟨ρ₀, hρ₀, hρa, hanti, k * log (a / ρ₀) + C, fun Ps hPs φ => ?_⟩
  -- existence and uniqueness on each ray
  have hex : ∀ θ, ∃ r ∈ Ioo 0 ρ₀, wireFlux μ₀ I a z₀ θ φ r = Ps := by
    intro θ
    set r₁ := a * exp (-((Ps + C) / k))
    have hr₁ : 0 < r₁ := by positivity
    have hlt : (Ps + C) / k > log (a / ρ₀) := by
      rw [gt_iff_lt, lt_div_iff₀ hk0]; nlinarith
    have hr₁ρ : r₁ < ρ₀ := by
      have h1 : exp (-((Ps + C) / k)) < exp (-log (a / ρ₀)) := exp_lt_exp.mpr (by linarith)
      have he : exp (-log (a / ρ₀)) = ρ₀ / a := by
        rw [exp_neg, exp_log (by positivity), inv_div]
      rw [he] at h1
      calc r₁ < a * (ρ₀ / a) := mul_lt_mul_of_pos_left h1 ha
        _ = ρ₀ := by field_simp
    have hup := (abs_le.mp (hC r₁ hr₁ (by linarith) θ φ)).1
    have hlo := (abs_le.mp (hC ρ₀ hρ₀ hρa θ φ)).2
    have hlog₁ : log (a / r₁) = (Ps + C) / k := by
      rw [show a / r₁ = exp ((Ps + C) / k) by
        simp only [r₁]; rw [exp_neg]; field_simp, log_exp]
    rw [hlog₁, mul_div_cancel₀ _ hk0.ne'] at hup
    have hcont : ContinuousOn (wireFlux μ₀ I a z₀ θ φ) (Icc r₁ ρ₀) :=
      (continuousOn_wireFlux_r ha θ φ).mono fun r hr => ⟨hr₁.trans_le hr.1, hr.2.trans_lt hρ₀a⟩
    have hmem : Ps ∈ Icc (wireFlux μ₀ I a z₀ θ φ ρ₀) (wireFlux μ₀ I a z₀ θ φ r₁) :=
      ⟨by simp only [wireFlux]; linarith, by simp only [wireFlux]; linarith⟩
    obtain ⟨r, hr, hrP⟩ := intermediate_value_Icc' hr₁ρ.le hcont hmem
    refine ⟨r, ⟨hr₁.trans_le hr.1, lt_of_le_of_ne hr.2 ?_⟩, hrP⟩
    rintro rfl
    simp only [wireFlux] at hrP
    linarith
  have huniq : ∀ θ, ∀ r ∈ Ioo 0 ρ₀, ∀ r' ∈ Ioo 0 ρ₀, wireFlux μ₀ I a z₀ θ φ r = Ps →
      wireFlux μ₀ I a z₀ θ φ r' = Ps → r = r' := fun θ r hr r' hr' h h' =>
    (hanti θ φ).injOn ⟨hr.1, hr.2.le⟩ ⟨hr'.1, hr'.2.le⟩ (h.trans h'.symm)
  choose ρs hρs hρP using hex
  refine ⟨ρs, ?_, fun θ => ?_, fun θ => ⟨hρs θ, hρP θ, fun r hr h => huniq θ r hr _ (hρs θ) h
    (hρP θ)⟩⟩
  · -- continuity: squeeze between nearby radii, using strict monotonicity
    rw [continuous_iff_continuousAt]
    intro θ₀
    set r := ρs θ₀
    have hr := hρs θ₀
    refine tendsto_order.2 ⟨fun l hl => ?_, fun u hu => ?_⟩
    · set l' := max l (r / 2)
      have hl'r : l' < r := max_lt hl (by linarith [hr.1])
      have hl'0 : 0 < l' := lt_max_of_lt_right (by linarith [hr.1])
      have hlt : Ps < wireFlux μ₀ I a z₀ θ₀ φ l' := by
        rw [← hρP θ₀]
        exact hanti θ₀ φ ⟨hl'0, by linarith [hr.2]⟩ ⟨hr.1, hr.2.le⟩ hl'r
      filter_upwards [(continuousAt_const (y := Ps)).eventually_lt
        (continuousAt_wireFlux_theta ha hl'0 (by linarith [hr.2]) φ) hlt] with θ hθ
      by_contra hle
      push Not at hle
      have hle' : ρs θ ≤ l' := hle.trans (le_max_left _ _)
      have := (hanti θ φ).antitoneOn ⟨(hρs θ).1, (hρs θ).2.le⟩
        ⟨hl'0, by linarith [hr.2]⟩ hle'
      rw [hρP θ] at this
      linarith
    · set u' := min u ((r + ρ₀) / 2)
      have hru' : r < u' := lt_min hu (by linarith [hr.2])
      have hu'ρ : u' ≤ ρ₀ := (min_le_right _ _).trans (by linarith [hr.2])
      have hu'0 : 0 < u' := hr.1.trans hru'
      have hlt : wireFlux μ₀ I a z₀ θ₀ φ u' < Ps := by
        rw [← hρP θ₀]
        exact hanti θ₀ φ ⟨hr.1, hr.2.le⟩ ⟨hu'0, hu'ρ⟩ hru'
      filter_upwards [(continuousAt_wireFlux_theta ha hu'0 (by linarith) φ).eventually_lt
        (continuousAt_const (y := Ps)) hlt] with θ hθ
      by_contra hle
      push Not at hle
      have hle' : u' ≤ ρs θ := (min_le_left _ _).trans hle
      have := (hanti θ φ).antitoneOn ⟨hu'0, hu'ρ⟩ ⟨(hρs θ).1, (hρs θ).2.le⟩ hle'
      rw [hρP θ] at this
      linarith
  · exact (huniq θ _ (hρs (θ + 2 * π)) _ (hρs θ)
      ((wireFlux_add_two_pi θ φ _).symm.trans (hρP (θ + 2 * π))) (hρP θ))

end PlasmaLean.Fields.Loop
