/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import PlasmaLean.Theory.Stability.VacuumGapFlux
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! # Slab localization, absolute momentum and the compact launch

Finite spatial and momentum windows bound the concentration of a Fourier transform.
The resulting CDF envelope yields first and clipped second moments and a relativistic energy floor.
The vessel volume independently bounds both deterministic and random closed-fuel inventories.
N-271 specifies the magnetic operator domain and its connection to these estimates.
-/

public section
open MeasureTheory Set
open scoped ENNReal
namespace PlasmaLean.Design.QuantumSlabLaunch

/-- Integrating the localization envelope after substituting the square of
the momentum parameter gives a polynomial in the outside amplitude. -/
theorem envelope_integral {r : ℝ} (hr : r ≤ 1) :
    (∫ x in 0..(1 - r) ^ 2, 1 - (Real.sqrt x + r) ^ 2) = (1 - r) ^ 3 * (3 + r) / 6 := by
  let g : ℝ → ℝ := fun x => 1 - (Real.sqrt x + r) ^ 2
  let F : ℝ → ℝ := fun t => (1 - r ^ 2) * t ^ 2 - (4 * r / 3) * t ^ 3 - t ^ 4 / 2
  have Hsub := intervalIntegral.integral_comp_mul_deriv
    (a := 0) (b := 1 - r) (f := fun t : ℝ => t ^ 2) (f' := fun t => 2 * t) (g := g)
    (fun x _ => by simpa using hasDerivAt_pow 2 x)
    (by fun_prop) (by dsimp [g]; fun_prop)
  have Hpoly : (∫ t in 0..1 - r, (1 - (t + r) ^ 2) * (2 * t)) = F (1 - r) - F 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t _
      dsimp [F]
      convert (((hasDerivAt_pow 2 t).const_mul (1 - r ^ 2)).sub
        ((hasDerivAt_pow 3 t).const_mul (4 * r / 3))).sub
        ((hasDerivAt_pow 4 t).div_const 2) using 1
      simp
      ring
    · have hc : Continuous (fun t : ℝ => (1 - (t + r) ^ 2) * (2 * t)) := by fun_prop
      exact hc.intervalIntegrable _ _
  change (∫ x in 0..(1 - r) ^ 2, g x) = _
  rw [show (0 : ℝ) = (0 : ℝ) ^ 2 by norm_num, ← Hsub]
  calc
    _ = ∫ t in 0..1 - r, (1 - (t + r) ^ 2) * (2 * t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ 1 - r)] at ht
      simp [g, Real.sqrt_sq ht.1]
    _ = _ := Hpoly.trans (by dsimp [F]; ring)

/-- Lower integration of a pointwise tail probability bound for a bounded
nonnegative observable. The measure may have atoms. -/
private theorem tail_integral_le_mean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (y : Ω → ℝ) (hy : Integrable y μ) {M : ℝ} (hM : 0 ≤ M)
    (hpos : ∀ a, 0 ≤ y a) (hcap : ∀ a, y a ≤ M) (g : ℝ → ℝ) (hg : Continuous g)
    (htail : ∀ t ∈ Icc 0 M, g t ≤ μ.real {a | t ≤ y a}) :
    (∫ t in 0..M, g t) ≤ ∫ a, y a ∂μ := by
  have hly := hy.integral_eq_integral_Ioc_meas_le
    (Filter.Eventually.of_forall hpos) (Filter.Eventually.of_forall hcap)
  have ha : Antitone (fun t : ℝ => μ.real {a | t ≤ y a}) :=
    fun _ _ ht => measureReal_mono (fun _ h => ht.trans h)
  calc
    _ ≤ ∫ t in 0..M, μ.real {a | t ≤ y a} :=
      intervalIntegral.integral_mono_on hM (hg.intervalIntegrable _ _) ha.intervalIntegrable htail
    _ = ∫ a, y a ∂μ := by rw [intervalIntegral.integral_of_le hM, hly]

/-- Layer cake on the truncated observable yields a first-moment bound for
every measurable nonnegative momentum law obeying the CDF envelope. -/
theorem momentum_from_cdf {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (x : Ω → ℝ) (hx : Measurable x) (hi : Integrable x μ)
    (hpos : ∀ a, 0 ≤ x a) {r : ℝ} (hr : r ≤ 1)
    (hcdf : ∀ t, 0 ≤ t → μ.real {a | x a ≤ t} ≤ (Real.sqrt t + r) ^ 2) :
    (1 - r) ^ 3 * (3 + r) / 6 ≤ ∫ a, x a ∂μ := by
  let M := (1 - r) ^ 2
  let y : Ω → ℝ := fun a => min (x a) M
  have hM : 0 ≤ M := sq_nonneg _
  have hy : Integrable y μ := hi.inf (integrable_const M)
  rw [← envelope_integral hr]
  calc
    _ ≤ ∫ a, y a ∂μ := by
      apply tail_integral_le_mean μ y hy hM (fun a => le_min (hpos a) hM)
        (fun a => min_le_right _ _) _ (by fun_prop)
      intro t ht
      have hcomp := probReal_compl_eq_one_sub (μ := μ)
        (measurableSet_le hx (measurable_const (a := t)))
      have hsub : {a | x a ≤ t}ᶜ ⊆ {a | t ≤ y a} := by
        intro a h
        exact le_min (le_of_lt (lt_of_not_ge h)) ht.2
      linarith only [hcomp, measureReal_mono (μ := μ) hsub, hcdf t ht.1]
    _ ≤ _ := integral_mono hy hi (fun a => min_le_left _ _)

/-- Integrating the fourth-root CDF envelope for the square of clipped
momentum, with the substitution x = t⁴. -/
theorem squared_envelope_integral {r : ℝ} (hr : r ≤ 1) :
    (∫ x in 0..(1 - r) ^ 4, 1 - (Real.sqrt (Real.sqrt x) + r) ^ 2) =
      (1 - r) ^ 5 * (5 + r) / 15 := by
  let g : ℝ → ℝ := fun x => 1 - (Real.sqrt (Real.sqrt x) + r) ^ 2
  let F : ℝ → ℝ := fun t => (1 - r ^ 2) * t ^ 4 - (8 * r / 5) * t ^ 5 - 2 * t ^ 6 / 3
  have Hsub := intervalIntegral.integral_comp_mul_deriv
    (a := 0) (b := 1 - r) (f := fun t : ℝ => t ^ 4) (f' := fun t => 4 * t ^ 3) (g := g)
    (fun x _ => by simpa using hasDerivAt_pow 4 x)
    (by fun_prop) (by dsimp [g]; fun_prop)
  have Hpoly : (∫ t in 0..1 - r, (1 - (t + r) ^ 2) * (4 * t ^ 3)) = F (1 - r) - F 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t _
      dsimp [F]
      convert (((hasDerivAt_pow 4 t).const_mul (1 - r ^ 2)).sub
        ((hasDerivAt_pow 5 t).const_mul (8 * r / 5))).sub
        (((hasDerivAt_pow 6 t).const_mul 2).div_const 3) using 1
      simp
      ring
    · have hc : Continuous (fun t : ℝ => (1 - (t + r) ^ 2) * (4 * t ^ 3)) := by fun_prop
      exact hc.intervalIntegrable _ _
  change (∫ x in 0..(1 - r) ^ 4, g x) = _
  rw [show (0 : ℝ) = (0 : ℝ) ^ 4 by norm_num, ← Hsub]
  calc
    _ = ∫ t in 0..1 - r, (1 - (t + r) ^ 2) * (4 * t ^ 3) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ 1 - r)] at ht
      have h4 : t ^ 4 = (t ^ 2) ^ 2 := by ring
      simp [g, h4, Real.sqrt_sq (sq_nonneg t), Real.sqrt_sq ht.1]
    _ = _ := Hpoly.trans (by dsimp [F]; ring)

/-- CDF control alone gives the clipped second moment, without assuming a
finite first or second moment of the original distribution. -/
theorem clipped_second_moment_from_cdf {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (x : Ω → ℝ) (hx : Measurable x) (hpos : ∀ a, 0 ≤ x a)
    {r : ℝ} (hr : r ≤ 1)
    (hcdf : ∀ t, 0 ≤ t → μ.real {a | x a ≤ t} ≤ (Real.sqrt t + r) ^ 2) :
    (1 - r) ^ 5 * (5 + r) / 15 ≤ ∫ a, (min (x a) ((1 - r) ^ 2)) ^ 2 ∂μ := by
  let M := (1 - r) ^ 2
  let z : Ω → ℝ := fun a => min (x a) M
  have hM : 0 ≤ M := sq_nonneg _
  have hz : ∀ a, 0 ≤ z a := fun a => le_min (hpos a) hM
  have hbound (a : Ω) : z a ^ 2 ≤ (1 - r) ^ 4 := by
    calc
      _ ≤ M ^ 2 := pow_le_pow_left₀ (hz a) (min_le_right _ _) 2
      _ = _ := by dsimp [M]; ring
  have hi : Integrable (fun a => z a ^ 2) μ :=
    (integrable_const ((1 - r) ^ 4)).mono_nonneg
      (((hx.min measurable_const).pow_const 2).aestronglyMeasurable)
      (Filter.Eventually.of_forall (fun a => sq_nonneg (z a))) (Filter.Eventually.of_forall hbound)
  rw [← squared_envelope_integral hr]
  apply tail_integral_le_mean μ _ hi (by positivity) (fun a => sq_nonneg (z a)) hbound _
    (by fun_prop)
  intro t ht
  have hcomp := probReal_compl_eq_one_sub (μ := μ)
    (measurableSet_le hx (measurable_const (a := Real.sqrt t)))
  have ht' : Real.sqrt t ≤ M := (Real.sqrt_le_iff.mpr ⟨hM, by
    exact ht.2.trans_eq (by dsimp [M]; ring)⟩)
  have hsub : {a | x a ≤ Real.sqrt t}ᶜ ⊆ {a | t ≤ z a ^ 2} := by
    intro a h
    have hza : Real.sqrt t ≤ z a := le_min (le_of_lt (lt_of_not_ge h)) ht'
    simpa [Real.sq_sqrt ht.1] using pow_le_pow_left₀ (Real.sqrt_nonneg t) hza 2
  linarith only [hcomp, measureReal_mono (μ := μ) hsub, hcdf _ (Real.sqrt_nonneg t)]

/-- Both exact polynomial weights clear the momentum floors used in the
electron energy exclusion, in keV with momentum multiplied by c. -/
theorem momentum_floors :
    (167 : ℝ) < 1080 * ((1 - 0.347) ^ 3 * (3 + 0.347) / 6) ∧
    (406 : ℝ) < 1080 * ((1 - 0.1) ^ 3 * (3 + 0.1) / 6) := by norm_num

/-- Rational arithmetic for a stronger localized kinetic-energy test using
the truncated second moment. At r = 0.423 the total energy denominator
is below 1138 keV and the orbital result clears 23.69 keV. -/
theorem clipped_energy_fixture :
    ((512 : ℝ) ^ 2 + (1080 * (1 - 0.423) ^ 2) ^ 2 < 626 ^ 2) ∧
    (23.69 : ℝ) * 1138 < 1080 ^ 2 * (1 - 0.423) ^ 5 * (5 + 0.423) / 15 := by
  norm_num

/-- Pointwise relativistic dispersion majorizes the clipped squared-momentum
law at the numerical electron mass and slab width. Both the actual mass and
momentum scale are allowed to vary on the physically relevant side. -/
theorem clipped_dispersion {x m scale : ℝ} (hx : 0 ≤ x) (hm : m ≤ 512) (hs : 1080 ≤ scale) :
    (1080 ^ 2 / 1138) * (min x ((1 - 0.423) ^ 2)) ^ 2 ≤
      Real.sqrt (m ^ 2 + (scale * x) ^ 2) - m := by
  let z := min x ((1 - 0.423) ^ 2)
  let e := (1080 ^ 2 / 1138) * z ^ 2
  have hz : 0 ≤ z := le_min hx (sq_nonneg _)
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hZ := pow_le_pow_left₀ hz (min_le_right x ((1 - 0.423) ^ 2)) 2
  change z ^ 2 ≤ _ at hZ
  have hemax : e ≤ 114 := by dsimp [e]; linarith only [hZ]
  have hh : (2 * m + e) * e ≤ 1138 * e :=
    mul_le_mul_of_nonneg_right (by linarith only [hm, hemax]) he
  have hsx : 1080 * z ≤ scale * x :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hs hx)
  have hsx2 := pow_le_pow_left₀ (mul_nonneg (by norm_num) hz) hsx 2
  have H : (e + m) ^ 2 ≤ m ^ 2 + (scale * x) ^ 2 := by
    have hid : 1138 * e = (1080 * z) ^ 2 := by dsimp [e]; ring
    linarith only [hh, hid, hsx2]
  exact (le_sub_iff_add_le).mpr (Real.le_sqrt_of_sq_le H)

/-- An actual momentum probability law with at most 0.423 outside amplitude
cannot meet a mean one-body orbital budget of 23.69 keV. The energy averaged
here is the measured vertical dispersion; form order gives the full operator
energy comparison in the manuscript. -/
theorem orbital_energy_from_cdf {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (x : Ω → ℝ) (hx : Measurable x) (hpos : ∀ a, 0 ≤ x a)
    {m scale : ℝ} (hm : m ≤ 512) (hs : 1080 ≤ scale)
    (henergy : Integrable (fun a => Real.sqrt (m ^ 2 + (scale * x a) ^ 2) - m) μ)
    (hcdf : ∀ t, 0 ≤ t → μ.real {a | x a ≤ t} ≤ (Real.sqrt t + 0.423) ^ 2) :
    23.69 < ∫ a, Real.sqrt (m ^ 2 + (scale * x a) ^ 2) - m ∂μ := by
  let z : Ω → ℝ := fun a => min (x a) ((1 - 0.423) ^ 2)
  let k : ℝ := 1080 ^ 2 / 1138
  have hk : 0 ≤ k := by norm_num [k]
  have hcomp (a : Ω) := clipped_dispersion (hpos a) hm hs
  have hi : Integrable (fun a => k * z a ^ 2) μ :=
    henergy.mono_nonneg
      ((measurable_const.mul ((hx.min measurable_const).pow_const 2)).aestronglyMeasurable)
      (Filter.Eventually.of_forall (fun a => mul_nonneg hk (sq_nonneg (z a))))
      (Filter.Eventually.of_forall hcomp)
  have h := integral_mono hi henergy hcomp
  rw [integral_const_mul] at h
  have hmoment := clipped_second_moment_from_cdf μ x hx hpos (by norm_num) hcdf
  change _ ≤ ∫ a, z a ^ 2 ∂μ at hmoment
  dsimp [k] at h
  linarith only [hmoment, h, clipped_energy_fixture.2]

/-- A nonnegative spin perturbation cap is allowed on the squared
relativistic dispersion. P and m are expressed in energy units. -/
theorem energy_exceeds {m P Δ threshold : ℝ}
    (h : 2 * m * threshold + threshold ^ 2 + Δ < P ^ 2) :
    threshold < Real.sqrt (m ^ 2 + P ^ 2 - Δ) - m := by
  have hs : (m + threshold) ^ 2 < m ^ 2 + P ^ 2 - Δ := by linarith only [h]
  have hnon := (sq_nonneg (m + threshold)).trans hs.le
  have hroot := Real.sq_sqrt hnon
  nlinarith only [hs, hroot, Real.sqrt_nonneg (m ^ 2 + P ^ 2 - Δ)]

/-- The directional momentum bounds imply incompatible kinetic energies
even with a uniform squared-energy spin debit of 0.00032 keV². -/
theorem electron_floors {m Δ : ℝ} (hm' : m ≤ 512) (hΔ : Δ ≤ 0.00032) :
    (26 : ℝ) < Real.sqrt (m ^ 2 + 167 ^ 2 - Δ) - m ∧
    (140 : ℝ) < Real.sqrt (m ^ 2 + 406 ^ 2 - Δ) - m ∧
    (680 : ℝ) < Real.sqrt (m ^ 2 + 1080 ^ 2 - Δ) - m := by
  refine ⟨energy_exceeds ?_, energy_exceeds ?_, energy_exceeds ?_⟩ <;> linarith only [hm', hΔ]

/-- A conservative enclosure of the true toroidal volume gives fewer
than one nominal pair through 107 metres at the N-265 repeat floor. -/
theorem expected_pairs {R pairs : ℝ} (hR : 0 ≤ R)
    (h : pairs ≤ (5e19 : ℝ) * 2 * (22 / 7) ^ 2 * (1.00034 / (2 ^ 45)) ^ 2 * R ^ 3) :
    (R ≤ 10 → pairs < 0.00081) ∧ (1 ≤ pairs → 107 < R) := by
  constructor
  · intro hr
    have h' := pow_le_pow_left₀ hR hr 3
    linarith only [h, h']
  · intro hp
    by_contra! hr
    have h' := pow_le_pow_left₀ hR hr 3
    linarith only [h, hp, h']

/-- A hard initial triton count, together with no new tritons and one
triton consumed per event, rules out every event at every finite horizon.
An expectation cap alone does not supply the integer count hypothesis. -/
theorem no_burn_of_hard_count {R : ℝ} (hR : 0 ≤ R) (h10 : R ≤ 10)
    (initial : ℕ) (events : ℝ → ℕ)
    (hcount : (initial : ℝ) ≤ (5e19 : ℝ) * 2 * (22 / 7) ^ 2 *
      (1.00034 / (2 ^ 45)) ^ 2 * R ^ 3)
    (hstock : ∀ t, 0 ≤ t → events t ≤ initial) :
    initial = 0 ∧ ∀ t, 0 ≤ t → events t = 0 := by
  have hsmall := (expected_pairs hR hcount).1 h10
  have hlt : (initial : ℝ) < 1 := lt_trans hsmall (by norm_num)
  have hn : initial < 1 := by exact_mod_cast hlt
  have hz : initial = 0 := by omega
  exact ⟨hz, fun t ht => Nat.eq_zero_of_le_zero (hz ▸ hstock t ht)⟩

/-- Convert the high-repeat vessel enclosure into the momentum scale used by the localization
test. The half-width is in metres and ℏc is in keV m. -/
theorem compact_fourier_scale {R a hbarC : ℝ} (ha : 0 < a) (hR : R ≤ 10)
    (hencl : a ≤ 1.00034 * R / 2 ^ 45) (hunit : 1.97e-10 ≤ hbarC) :
    1080 < Real.pi * hbarC / (2 * a) := by
  apply (lt_div_iff₀ (by positivity)).2
  have hnum : (3.14 : ℝ) * 1.97e-10 ≤ Real.pi * hbarC := by
    gcongr
    exact Real.pi_gt_d2.le
  linarith only [hencl, hR, hnum]

/-- Two finite windows and an essentially bounded scalar kernel: the squared
L² output is bounded by the two window masses times the squared kernel cap
and the input energy. The inner integral is the genuine Bochner integral. -/
theorem restricted_kernel_sq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (K : Y → X → ℂ) (f : X → ℂ) (hK : Measurable (Function.uncurry K))
    (hfm : Measurable f) (hf : MemLp f 2 μ) {c : ℝ} (hc : 0 ≤ c)
    (hcap : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, ‖K y x‖ ≤ c) :
    (∫ y, ‖∫ x, K y x * f x ∂μ‖ ^ 2 ∂ν) ≤
      ν.real univ * μ.real univ * c ^ 2 * ∫ x, ‖f x‖ ^ 2 ∂μ := by
  let S := ∫ x, ‖f x‖ ^ 2 ∂μ
  have hS : 0 ≤ S := integral_nonneg fun x => sq_nonneg ‖f x‖
  have hw : 0 ≤ μ.real univ := measureReal_nonneg
  have hCS := PlasmaLean.Stability.VacuumGapFlux.gap_l1_bound μ hf
  have hL1 := hf.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hker : Measurable (fun z : Y × X => K z.1 z.2 * f z.2) :=
    hK.mul (hfm.comp measurable_snd)
  have hmeas := hker.stronglyMeasurable.integral_prod_right' (ν := μ)
  have hpoint : ∀ᵐ y ∂ν, ‖∫ x, K y x * f x ∂μ‖ ^ 2 ≤ μ.real univ * c ^ 2 * S := by
    filter_upwards [hcap] with y hy
    have hsec : Measurable (fun x => K y x * f x) :=
      hker.comp (measurable_const.prodMk measurable_id)
    have hdom : ∀ᵐ x ∂μ, ‖K y x * f x‖ ≤ c * ‖f x‖ := hy.mono fun x h => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
    have hweight := hL1.norm.const_mul c
    have hint : Integrable (fun x => ‖K y x * f x‖) μ :=
      hweight.mono_nonneg hsec.norm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun _ => norm_nonneg _) hdom
    have hl : ‖∫ x, K y x * f x ∂μ‖ ≤ c * (Real.sqrt S * Real.sqrt (μ.real univ)) := by
      refine (norm_integral_le_integral_norm _).trans
        ((integral_mono_ae hint hweight hdom).trans ?_)
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hCS hc
    refine (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans_eq ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hS, Real.sq_sqrt hw]
    ring
  have hi : Integrable (fun y => ‖∫ x, K y x * f x ∂μ‖ ^ 2) ν :=
    (integrable_const (μ.real univ * c ^ 2 * S)).mono_nonneg
      (hmeas.measurable.norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) hpoint
  refine (integral_mono_ae hi (integrable_const _) hpoint).trans_eq ?_
  rw [integral_const, smul_eq_mul]
  dsimp [S]
  ring

/-- The physical one-dimensional Fourier kernel on two closed intervals,
with normalization (2πℏ)^(-1/2); endpoints may coincide. -/
theorem fourier_interval_sq {a b lo hi ℏ : ℝ} (hab : a ≤ b) (hp : lo ≤ hi)
    (hh : 0 < ℏ) (f : ℝ → ℂ) (hfm : Measurable f)
    (hf : MemLp f 2 (volume.restrict (Icc a b))) :
    (∫ p in Icc lo hi, ‖∫ x in Icc a b,
      ((Real.sqrt (2 * Real.pi * ℏ))⁻¹ : ℂ) *
        Complex.exp (((-p * x / ℏ : ℝ) : ℂ) * Complex.I) * f x‖ ^ 2) ≤
      ((hi - lo) * (b - a) / (2 * Real.pi * ℏ)) * ∫ x in Icc a b, ‖f x‖ ^ 2 := by
  let K (p x : ℝ) : ℂ := ((Real.sqrt (2 * Real.pi * ℏ))⁻¹ : ℂ) *
    Complex.exp (((-p * x / ℏ : ℝ) : ℂ) * Complex.I)
  have hbase : 0 < 2 * Real.pi * ℏ := by positivity
  have hnorm (p x : ℝ) : ‖K p x‖ = (Real.sqrt (2 * Real.pi * ℏ))⁻¹ := by
    simp [K, Complex.norm_exp, Complex.mul_re, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h := restricted_kernel_sq (volume.restrict (Icc a b)) (volume.restrict (Icc lo hi))
    K f (by unfold Function.uncurry K; fun_prop) hfm hf (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (Filter.Eventually.of_forall fun p => Filter.Eventually.of_forall fun x => (hnorm p x).le)
  change (∫ p in Icc lo hi, ‖∫ x in Icc a b, K p x * f x‖ ^ 2) ≤ _
  refine h.trans_eq ?_
  rw [measureReal_restrict_apply MeasurableSet.univ, measureReal_restrict_apply MeasurableSet.univ,
    univ_inter, univ_inter, Real.volume_real_Icc_of_le hp, Real.volume_real_Icc_of_le hab,
    inv_pow, Real.sq_sqrt hbase.le, div_eq_mul_inv]

/-- A contraction testing a momentum window and a position window with small overlap give
a quantitative probability bound for any normalized state, including a purified mixture. -/
theorem window_probability_of_overlap {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (position momentum : E →L[𝕜] E)
    (state : E) {t r : ℝ} (hstate : ‖state‖ ≤ 1) (hmiss : ‖state - position state‖ ≤ r)
    (hcon : ‖momentum‖ ≤ 1) (hoverlap : ‖momentum.comp position‖ ≤ Real.sqrt t) :
    ‖momentum state‖ ^ 2 ≤ (Real.sqrt t + r) ^ 2 := by
  have hres := momentum.le_opNorm (state - position state)
  have hpos := (momentum.comp position).le_opNorm state
  have hfirst : ‖momentum (state - position state)‖ ≤ r := by
    calc
      _ ≤ ‖momentum‖ * ‖state - position state‖ := hres
      _ ≤ 1 * ‖state - position state‖ := by gcongr
      _ ≤ r := by simpa only [one_mul] using hmiss
  have hsecond : ‖momentum (position state)‖ ≤ Real.sqrt t := by
    calc
      _ ≤ ‖momentum.comp position‖ * ‖state‖ := hpos
      _ ≤ Real.sqrt t * 1 := by gcongr
      _ = Real.sqrt t := mul_one _
  have hsum : ‖momentum state‖ ≤ Real.sqrt t + r := by
    calc
      _ = ‖momentum (position state) + momentum (state - position state)‖ := by
        rw [← map_add]
        abel_nf
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hsecond hfirst)
  exact pow_le_pow_left₀ (norm_nonneg _) hsum 2

/-- Any measurable success event requiring at least `k` nuclei is bounded by the mean stock.
This also applies to reaching a burn target at any one of a family of observation times. -/
theorem success_probability_of_stock {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (stock : Ω → ℕ) (k : ℕ) {success : Set Ω}
    (hs : MeasurableSet success) (hi : Integrable (fun ω => (stock ω : ℝ)) μ)
    (hstock : ∀ ω ∈ success, k ≤ stock ω) :
    μ.real success * k ≤ ∫ ω, (stock ω : ℝ) ∂μ := by
  have pointwise (ω : Ω) : success.indicator (fun _ => (k : ℝ)) ω ≤ (stock ω : ℝ) := by
    by_cases h : ω ∈ success
    · simpa only [Set.indicator_of_mem h, Nat.cast_le] using hstock ω h
    · simp [Set.indicator_of_notMem h]
  have bound := integral_mono ((integrable_const (k : ℝ)).indicator hs) hi pointwise
  simpa only [integral_indicator_const _ hs, smul_eq_mul] using bound

/-- A cap on the mean initial inventory limits the probability of even one primary reaction
over the entire closed-fuel experiment, including a random choice of stopping time. -/
theorem compact_ever_burn_probability {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (initial : Ω → ℕ) (events : ℝ → Ω → ℕ)
    (hi : Integrable (fun ω => (initial ω : ℝ)) μ) {R : ℝ} (hR : 0 ≤ R) (h10 : R ≤ 10)
    (hmean : (∫ ω, (initial ω : ℝ) ∂μ) ≤ (5e19 : ℝ) * 2 * (22 / 7) ^ 2 *
      (1.00034 / (2 ^ 45)) ^ 2 * R ^ 3)
    (stock : ∀ t, 0 ≤ t → ∀ ω, events t ω ≤ initial ω)
    (hs : MeasurableSet {ω | ∃ t, 0 ≤ t ∧ 0 < events t ω}) :
    μ.real {ω | ∃ t, 0 ≤ t ∧ 0 < events t ω} < 0.00081 := by
  have bound := success_probability_of_stock μ initial 1 hs hi (by
    rintro ω ⟨t, ht, hadEvent⟩
    exact hadEvent.trans_le (stock t ht ω))
  simpa using bound.trans_lt ((expected_pairs hR hmean).1 h10)

end PlasmaLean.Design.QuantumSlabLaunch
