module

public import PlasmaLean.Theory.Kinetic.FullOrbitPulse
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic

/-!
# Integrating full-orbit first-exit clearances on the hot core

The aperture is averaged over the whole spatial launch volume. The supplied
conditional first-hit bound comes from the cylindrical Lorentz excursion
up to the first hit. The SI corollaries use keV for both energy and momentum
times light speed, and the normalized distributions include unbounded tails.
-/

public section
noncomputable section
namespace PlasmaLean.Design.HotCoreThermalRetention
open MeasureTheory Set Real

/-- The exact circular-subtube estimate gives this global affine upper bound
on the possibly clipped conditional first-hit fraction, including large widths. -/
theorem aperture {a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d) :
    1 - (max 0 (0.9999 * a - d) / (1.0001 * a)) ^ 2 ≤
      0.0004 + 2 * d / a := by
  have houter : 0 < 1.0001 * a := by positivity
  let x := max 0 (0.9999 * a - d) / (1.0001 * a)
  have hu : 1 - x ≤ 0.0002 + d / a := by
    dsimp [x]
    have h := (div_le_div_of_nonneg_right (le_max_right 0 (0.9999 * a - d)) houter.le)
    have hthin : 1 - (0.9999 * a - d) / (1.0001 * a) ≤ 0.0002 + d / a := by
      field_simp
      linarith
    linarith
  change 1 - x ^ 2 ≤ _
  rw [mul_div_assoc]
  nlinarith [sq_nonneg (1 - x)]

/-- Average initial meridional momentum factor on the isotropic sphere,
whose toroidal direction cosine has density one half on the unit interval pair. -/
theorem isotropic_pitch :
    (∫ x : ℝ in (-1)..1, Real.sqrt (1 - x ^ 2)) / 2 = Real.pi / 4 := by
  rw [integral_sqrt_one_sub_sq]
  ring

/-- Euler integral for a real power moment of the gamma weight. -/
theorem gamma_moment {k r : ℝ} (h : 0 < k + r) :
    (∫ x in Ioi (0 : ℝ), (exp (-x) * x ^ (k - 1)) * x ^ r) = Gamma (k + r) := by
  rw [Gamma_eq_integral h]
  apply integral_congr_ae
  have hpos := ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))
  filter_upwards [hpos] with x hx
  change 0 < x at hx
  rw [mul_assoc, ← Real.rpow_add hx]
  congr 2
  ring

/-- Relative to the gamma shape k=j+3/2, the true Jüttner correction is
(1+τx)√(1+τx/2). These are its normalization, energy and momentum integrands. -/
theorem juttner_factors {x τ : ℝ} (hx : 0 ≤ x) (hτ : 0 ≤ τ) :
    let w := (1 + τ * x) * Real.sqrt (1 + τ * x / 2)
    1 + τ * x ≤ w ∧
      x * w ≤ x * (1 + 5 / 4 * τ * x + (τ * x) ^ 2 / 4) ∧
      (Real.sqrt x * Real.sqrt (1 + τ * x / 2)) * w =
        Real.sqrt x * (1 + 3 / 2 * τ * x + (τ * x) ^ 2 / 2) := by
  dsimp only
  have hn : 0 ≤ τ * x := mul_nonneg hτ hx
  have hs := Real.sq_sqrt (show 0 ≤ 1 + τ * x / 2 by positivity)
  have hl : 1 ≤ Real.sqrt (1 + τ * x / 2) := by
    nlinarith [Real.sqrt_nonneg (1 + τ * x / 2)]
  have hh : Real.sqrt (1 + τ * x / 2) ≤ 1 + τ * x / 4 := by
    nlinarith [Real.sqrt_nonneg (1 + τ * x / 2), sq_nonneg (τ * x)]
  refine ⟨by simpa using mul_le_mul_of_nonneg_left hl (show 0 ≤ 1 + τ * x by positivity), ?_, ?_⟩
  · apply mul_le_mul_of_nonneg_left _ hx
    calc (1 + τ*x) * Real.sqrt (1 + τ*x/2) ≤ (1 + τ*x) * (1 + τ*x/4) :=
          mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by ring
  · linear_combination (Real.sqrt x * (1 + τ * x)) * hs

/-- The unnormalized radial momentum numerator at any shape k is integrated
exactly. The denominator is bounded separately. This integral is over the
entire positive energy axis, without a tail or a numerical quadrature. -/
theorem juttner_momentum_integral {k τ : ℝ} (hk : 0 < k) (hτ : 0 ≤ τ) :
    let g := fun x : ℝ => exp (-x) * x ^ (k - 1)
    let w := fun x : ℝ => (1 + τ * x) * Real.sqrt (1 + τ * x / 2)
    (∫ x in Ioi (0 : ℝ), g x * ((Real.sqrt x * Real.sqrt (1 + τ * x / 2)) * w x)) =
      Gamma (k + 0.5) + (3 * τ / 2) * Gamma (k + 1.5) +
      (τ ^ 2 / 2) * Gamma (k + 2.5) := by
  dsimp only
  let mon := fun (r x : ℝ) => exp (-x) * x ^ (k + r - 1)
  have hm (r : ℝ) (h : 0 < k + r) :
      IntegrableOn (mon r) (Ioi (0 : ℝ)) volume := Real.GammaIntegral_convergent h
  have hint (r : ℝ) (h : 0 < k + r) :
      ∫ x in Ioi (0 : ℝ), mon r x = Gamma (k + r) := (Real.Gamma_eq_integral h).symm
  have eq (x : ℝ) (hx : 0 < x) (r : ℝ) :
      mon r x = (exp (-x) * x ^ (k - 1)) * x ^ r := by
    dsimp [mon]
    rw [mul_assoc, ← Real.rpow_add hx]
    congr 2
    ring
  calc
    _ = ∫ x in Ioi (0 : ℝ), mon 0.5 x + (3 * τ / 2) * mon 1.5 x +
        (τ ^ 2 / 2) * mon 2.5 x := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
      change 0 < x at hx
      rw [(juttner_factors hx.le hτ).2.2, eq x hx, eq x hx, eq x hx,
        show (1.5 : ℝ) = 0.5 + 1 by norm_num, show (2.5 : ℝ) = 0.5 + 2 by norm_num,
        Real.rpow_add hx, Real.rpow_add hx, Real.rpow_one, Real.rpow_two, Real.sqrt_eq_rpow,
        show (1 : ℝ) / 2 = 0.5 by norm_num]
      ring
    _ = _ := by
      have hadd : IntegrableOn (fun x => mon 0.5 x + (3 * τ / 2) * mon 1.5 x) (Ioi 0) volume :=
        (hm 0.5 (by linarith)).add ((hm 1.5 (by linarith)).const_mul _)
      rw [integral_add hadd ((hm 2.5 (by linarith)).const_mul _),
        integral_add (hm 0.5 (by linarith)) ((hm 1.5 (by linarith)).const_mul _)]
      simp only [integral_const_mul, hint 0.5 (by linarith), hint 1.5 (by linarith),
        hint 2.5 (by linarith)]

/-- Integration on the full normalized momentum law of the already spatially
averaged first-hit fractions, keeping the actual meridional launch widths.
This same theorem takes the probability law biased by initial energy. -/
theorem integrated_loss {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {hit p pMer K : X → ℝ} {a A B C : ℝ} (ha : 0 < a)
    (hhit : Integrable hit μ) (hp : Integrable p μ) (hm : Integrable pMer μ) (hK : Integrable K μ)
    (pitch : (∫ x, pMer x ∂μ) = Real.pi / 4 * ∫ x, p x ∂μ)
    (hw : ∀ᵐ x ∂μ, 0 ≤ A * (p x + pMer x) + B * K x + C * p x)
    (first : ∀ᵐ x ∂μ, hit x ≤ 1 - (max 0 (0.9999 * a -
        (A * (p x + pMer x) + B * K x + C * p x)) / (1.0001 * a)) ^ 2) :
    (∫ x, hit x ∂μ) ≤ 0.0004 + (2 / a) *
      ((A * (1 + Real.pi / 4) + C) * (∫ x, p x ∂μ) + B * (∫ x, K x ∂μ)) := by
  let d := fun x => A * (p x + pMer x) + B * K x + C * p x
  have hA : Integrable (fun x => A * (p x + pMer x)) μ := (hp.add hm).const_mul A
  have hAB : Integrable (fun x => A * (p x + pMer x) + B * K x) μ := hA.add (hK.const_mul B)
  have hD : Integrable d μ := hAB.add (hp.const_mul C)
  have hi := integral_mono_ae hhit ((integrable_const (0.0004 : ℝ)).add (hD.const_mul (2 / a)))
      (show ∀ᵐ x ∂μ, hit x ≤ 0.0004 + (2 / a) * d x by
        filter_upwards [hw, first] with x hx hfirst
        calc hit x ≤ _ := hfirst
          _ ≤ 0.0004 + 2 * d x / a := aperture ha hx
          _ = _ := by ring)
  calc (∫ x, hit x ∂μ) ≤ ∫ x, 0.0004 + (2 / a) * d x ∂μ := hi
    _ = _ := by
      rw [integral_add (integrable_const _) (hD.const_mul _), integral_const_mul]
      dsimp only [d]
      rw [integral_add hAB (hp.const_mul C), integral_add hA (hK.const_mul B)]
      simp only [integral_const_mul, integral_add hp hm, pitch, integral_const,
        probReal_univ, smul_eq_mul, one_mul]
      ring

/-- A rational momentum envelope in keV, taking squared-root prefactor and
the half-integer gamma ratio from above. L and U bound the rest energy. -/
@[expose] def momentumCap (j L U pref g : ℝ) : ℝ :=
  pref * g * (1 + (3 / 2) * (j + 2) * (15 / L) +
    (j + 2) * (j + 3) * (15 / L) ^ 2 / 2) / (1 + (j + 1.5) * (15 / U))

/-- The corresponding all-energy mean kinetic energy envelope, in keV. -/
@[expose] def energyCap (j L U : ℝ) : ℝ :=
  15 * (j + 1.5) * (1 + 1.25 * (j + 2.5) * (15 / L) +
    (j + 2.5) * (j + 3.5) * (15 / L) ^ 2 / 4) / (1 + (j + 1.5) * (15 / U))

/-- Conservative total hit fraction through 16 seconds, with the shape,
guide error and radii specified in the note. Uplift π to 3.142. -/
@[expose] def siCost (L p k : ℝ) : ℝ :=
  0.0004 + (2 / 2.72) * (1000 * (1 + 3.142 / 4) * p / (299792458 * 4.999) +
    16 * (2000 * k / (5 * 4e9) + 299792458 * p / L * 1e-13))

/-- Direct SI cap for a measured mean momentum-times-c and mean kinetic energy,
after applying the first-hit volume estimate to every launch momentum. -/
theorem si_integrated_loss {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {hit p m K : X → ℝ} {L a P U : ℝ} (hL : 0 < L)
    (ha : 2.72 ≤ a) (hhit : Integrable hit μ) (hp : Integrable p μ)
    (hm : Integrable m μ) (hK : Integrable K μ)
    (hp0 : 0 ≤ ∫ x, p x ∂μ) (hK0 : 0 ≤ ∫ x, K x ∂μ)
    (hP : (∫ x, p x ∂μ) ≤ P) (hU : (∫ x, K x ∂μ) ≤ U)
    (pitch : (∫ x, m x ∂μ) = Real.pi / 4 * ∫ x, p x ∂μ) :
    let A : ℝ := 1000 / (299792458 * 4.999)
    let B : ℝ := 16 * 2000 / (5 * 4e9)
    let C : ℝ := 16 * 299792458 * 1e-13 / L
    (∀ᵐ x ∂μ, 0 ≤ A * (p x + m x) + B * K x + C * p x) →
    (∀ᵐ x ∂μ, hit x ≤ 1 - (max 0 (0.9999 * a -
      (A * (p x + m x) + B * K x + C * p x)) / (1.0001 * a)) ^ 2) →
    (∫ x, hit x ∂μ) ≤ siCost L P U := by
  dsimp only
  intro hw first
  have h := integrated_loss (by linarith : 0 < a) hhit hp hm hK pitch hw first
  apply h.trans
  unfold siCost
  have hpi : Real.pi ≤ 3.142 := by linarith [Real.pi_lt_d4]
  have hcoef : 0 ≤ 16 * 299792458 * 1e-13 / L := by positivity
  calc
    _ ≤ 0.0004 + 2 / 2.72 * (((1000 / (299792458 * 4.999)) * (1 + 3.142 / 4) +
        16 * 299792458 * 1e-13 / L) * P + (16 * 2000 / (5 * 4e9)) * U) := by gcongr
    _ = _ := by ring

/-- The six all-momentum estimates include a conservative upper square root
of 30U and upper ratios 2/√π or 8/(3√π), for j=0 and 1. -/
theorem nominal_fractions :
    let f := fun j L U pref g => siCost L (momentumCap j L U pref g) (energyCap j L U)
    f 0 1875000 1877000 7504 1.129 < 0.0079 ∧ f 1 1875000 1877000 7504 1.505 < 0.0104 ∧
    f 0 2808000 2810000 9182 1.129 < 0.0096 ∧ f 1 2808000 2810000 9182 1.505 < 0.0126 ∧
    f 0 510 512 124 1.129 < 0.00066 ∧ f 1 510 512 124 1.505 < 0.00076 := by
  norm_num [siCost, momentumCap, energyCap]

/-- Outward rounding for the three rest-energy square roots. -/
theorem nominal_roots :
    Real.sqrt (30 * 1877000) < 7504 ∧ Real.sqrt (30 * 2810000) < 9182 ∧
      Real.sqrt (30 * 512) < 124 := by
  refine ⟨(Real.sqrt_lt' (by norm_num)).mpr (by norm_num),
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num),
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

/-- Half-integer gamma moment coefficients are rounded upward strictly. -/
theorem nominal_gamma_coefficients :
    2 / Real.sqrt Real.pi < 1.129 ∧ 8 / (3 * Real.sqrt Real.pi) < 1.505 := by
  have hp := Real.sq_sqrt (le_of_lt Real.pi_pos)
  have hs := Real.sqrt_pos.mpr Real.pi_pos
  have hden : 0 < 3 * Real.sqrt Real.pi := by positivity
  refine ⟨(div_lt_iff₀ hs).mpr ?_, (div_lt_iff₀ hden).mpr ?_⟩
  all_goals nlinarith [Real.pi_gt_d4]

end PlasmaLean.Design.HotCoreThermalRetention
