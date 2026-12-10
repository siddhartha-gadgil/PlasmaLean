/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.CurlProduct
public import PlasmaLean.Theory.Fields.FluxSurfaceTwoForm
public import PlasmaLean.Theory.Fields.WeakQuasisymmetry
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic

/-!
# The first magnetic response of the prescribed hot/cold kinetic launch

The common spatial taper has nonzero gradient transverse to the original
guide. The charge-squared magnetic rotation of its initial velocity dipole
survives two time derivatives of the conduction current. Maxwell evolution
therefore has a nonzero fourth magnetic derivative on the transition.
-/

public section
noncomputable section
namespace PlasmaLean.Design.HarmonicLaunchResponse

open Fields Set MeasureTheory
open scoped RealInnerProductSpace Topology

/-- Relativistic kinetic energy at a dilated momentum grows at least linearly.
The two supplied shell equations are K²+2MK=(c|p|)² at the two momenta. -/
theorem mass_shell_dilation {M K K' r a : ℝ} (hM : 0 < M) (hK : 0 ≤ K) (hK' : 0 ≤ K')
    (ha : 1 ≤ a) (shell : K ^ 2 + 2 * M * K = r ^ 2)
    (dilated : K' ^ 2 + 2 * M * K' = (a * r) ^ 2) : a * K ≤ K' := by
  by_contra! low
  have a0 : 0 ≤ a := zero_le_one.trans ha
  have gap := mul_pos (sub_pos.mpr low)
    (show 0 < a * K + K' + 2 * M by positivity)
  nlinarith only [gap, dilated, congrArg (a ^ 2 * ·) shell,
    mul_nonneg (show 0 ≤ a * (a - 1) by exact mul_nonneg a0 (sub_nonneg.mpr ha))
      (mul_nonneg hM.le hK)]

/-- Radial change of variables gives the full three-dimensional a³ bound
for the Jüttner partition at a times the temperature. The common 4π cancels. -/
theorem radial_partition (K : ℝ → ℝ) {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ)
    (shell : ∀ r > 0, a * K r ≤ K (a * r))
    (hot : IntegrableOn (fun r => r ^ 2 * Real.exp (-K r / (a * θ))) (Ioi 0))
    (cold : IntegrableOn (fun r => r ^ 2 * Real.exp (-K r / θ)) (Ioi 0)) :
    (∫ r in Ioi 0, r ^ 2 * Real.exp (-K r / (a * θ))) ≤
      a ^ 3 * ∫ r in Ioi 0, r ^ 2 * Real.exp (-K r / θ) := by
  let F := fun r => r ^ 2 * Real.exp (-K r / (a * θ))
  let G := fun r => r ^ 2 * Real.exp (-K r / θ)
  have hi : IntegrableOn (fun r => F (a * r)) (Ioi 0) := by
    exact (integrableOn_Ioi_comp_mul_left_iff F 0 ha).mpr (by simpa using hot)
  have comp := setIntegral_mono_on hi (cold.const_mul (a ^ 2)) measurableSet_Ioi (by
    intro r hr
    change (a * r) ^ 2 * Real.exp (-K (a * r) / (a * θ)) ≤
      a ^ 2 * (r ^ 2 * Real.exp (-K r / θ))
    rw [mul_pow, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg a)
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg r)
    apply Real.exp_le_exp.mpr
    rw [div_le_div_iff₀ (mul_pos ha hθ) hθ]
    nlinarith only [mul_le_mul_of_nonneg_right (shell r hr) hθ.le])
  have scale := integral_comp_mul_left_Ioi' F 0 ha
  simp only [mul_zero, smul_eq_mul] at scale
  rw [integral_const_mul] at comp
  calc
    _ = a * ∫ r in Ioi 0, F (a * r) := scale.symm
    _ ≤ a * (a ^ 2 * ∫ r in Ioi 0, G r) := mul_le_mul_of_nonneg_left comp ha.le
    _ = _ := by dsimp [G]; ring

/-- The actual density and partition ratios imply pointwise positive excess
of hot particles even at zero momentum, with a declared fractional margin. -/
theorem population_excess {nh nc Zh Zc eh ec margin : ℝ} (hn : 0 ≤ nc)
    (hZ : 0 < Zc) (hZh : 0 < Zh) (he : 0 ≤ eh) (cool : ec ≤ eh)
    (partition : Zh ≤ 150 ^ 3 * Zc) (loads : nc * 150 ^ 3 ≤ (1 - margin) * nh) :
    margin * (nh * eh / Zh) ≤ nh * eh / Zh - nc * ec / Zc := by
  have counts : nc * Zh ≤ ((1 - margin) * nh) * Zc := by
    calc
      _ ≤ nc * (150 ^ 3 * Zc) := mul_le_mul_of_nonneg_left partition hn
      _ = (nc * 150 ^ 3) * Zc := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right loads hZ.le
  have energy := mul_le_mul_of_nonneg_right counts he
  have envelope := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cool hn) hZh.le
  field_simp [hZ.ne', hZh.ne']
  linarith only [energy, envelope]

/-- Exact pointwise fractions of the 15 keV hot laws surviving subtraction
of the 0.1 keV dilute edge laws for D and electrons respectively. -/
theorem nominal_ratios :
    (1e13 : ℝ) * 150 ^ 3 ≤ (1 - 0.325) * 5e19 ∧
    (1e13 : ℝ) * 150 ^ 3 ≤ (1 - 0.6625) * 1e20 := by norm_num

/-- The magnetic part of Dv applied to v×H eliminates the relativistic
rank-one correction and rotates the launch dipole with the positive sign. -/
theorem gyro_dipole (v H a : Space) (invMass invC₂ : ℝ) :
    ⟪invMass • (cross v H - (invC₂ * ⟪v, cross v H⟫) • v), a⟫ =
      invMass * ⟪v, cross H a⟫ := by
  rw [inner_cross_left_self, mul_zero, zero_smul, sub_zero, real_inner_smul_left]
  exact congrArg (invMass * ·) (magneticTwoForm_eq_cross_inner v H a).symm

/-- The linear spatial curl acts on smooth fields. Faraday and Ampère
differentiate three times; the gradient terms in the first two current jets
have zero curl. The last component has the explicitly positive Maxwell sign. -/
theorem maxwell_launch_jets {F : Type*} [AddCommGroup F] [Module ℝ F]
    (curl : F →ₗ[ℝ] F) (E B j : ℕ → F) {c₂ invε A : ℝ} (G K : F)
    (faraday : ∀ i < 4, B (i + 1) = -curl (E i))
    (ampere : ∀ i < 3, E (i + 1) = c₂ • curl (B i) - invε • j i)
    (electric : E 0 = 0) (vacuum : curl (B 0) = 0) (initial : j 0 = 0)
    (first : curl (j 1) = 0) (second : j 2 = G + A • K) (radial : curl G = 0) :
    B 1 = 0 ∧ B 2 = 0 ∧ B 3 = 0 ∧ B 4 = (invε * A) • curl K := by
  have b₁ : B 1 = 0 := by simpa [electric] using faraday 0 (by norm_num)
  have e₁ : E 1 = 0 := by simpa [vacuum, initial] using ampere 0 (by norm_num)
  have b₂ : B 2 = 0 := by simpa [e₁] using faraday 1 (by norm_num)
  have e₂ : E 2 = -(invε • j 1) := by simpa [b₁] using ampere 1 (by norm_num)
  have b₃ : B 3 = 0 := by simpa [e₂, first] using faraday 2 (by norm_num)
  have e₃ : E 3 = -(invε • j 2) := by simpa [b₂] using ampere 2 (by norm_num)
  refine ⟨b₁, b₂, b₃, ?_⟩
  simpa [e₃, second, radial, smul_smul] using faraday 3 (by norm_num)

/-- The physical test field wH has the opposite curl to the transverse
magnetic current direction when the filled guide has zero curl. -/
theorem test_field_curl {w : Space → ℝ} {H : Space → Space} {x : Space}
    (hw : DifferentiableAt ℝ w x) (hH : DifferentiableAt ℝ H x)
    (vacuum : curl (fderiv ℝ H x) = 0) :
    curl (fderiv ℝ (fun y => w y • H y) x) = -cross (H x) (gradient w x) := by
  rw [curl_fderiv_smul hw hH, vacuum, smul_zero, zero_add]
  simp only [cross, ← WithLp.toLp_neg, cross_anticomm (H x).ofLp]

/-- The compactly supported weak curl test with wH has curl −K.
Testing therefore produces the negative of the full squared norm, with no
uncertainty about the boundary of the plasma or its longitudinal period. -/
theorem signed_curl_test {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (K curlK test curlTest : X → Space)
    (weakCurl : (∫ x, ⟪curlK x, test x⟫ ∂μ) = ∫ x, ⟪K x, curlTest x⟫ ∂μ)
    (vac : ∀ᵐ x ∂μ, curlTest x = -K x) :
    (∫ x, ⟪curlK x, test x⟫ ∂μ) = -(∫ x, ‖K x‖ ^ 2 ∂μ) := by
  rw [weakCurl, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [vac] with x hx
  rw [hx, inner_neg_right, real_inner_self_eq_norm_sq]

/-- Any smooth taper with unit total drop pays at least the inverse-width
squared-gradient cost, regardless of whether the taper is monotone. -/
theorem taper_cost {u v : ℝ} (huv : u < v) (dw : ℝ → ℝ) (hc : ContinuousOn dw (Icc u v))
    (drop : (∫ r in u..v, dw r) = -1) : 1 / (v - u) ≤ ∫ r in u..v, dw r ^ 2 := by
  let k := 1 / (v - u)
  have hk : 0 < v - u := sub_pos.mpr huv
  have hd : IntervalIntegrable dw volume u v := hc.intervalIntegrable_of_Icc huv.le
  have sq : IntervalIntegrable (fun r => dw r ^ 2) volume u v :=
    (hc.pow 2).intervalIntegrable_of_Icc huv.le
  have aux : 0 ≤ ∫ r in u..v, (dw r ^ 2 + (2 * k) * dw r) + k ^ 2 := by
    apply intervalIntegral.integral_nonneg huv.le
    intro r hr
    nlinarith only [sq_nonneg (dw r + k)]
  rw [intervalIntegral.integral_add (sq.add (hd.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_add sq (hd.const_mul _), intervalIntegral.integral_const_mul,
    drop, intervalIntegral.integral_const, smul_eq_mul] at aux
  dsimp [k] at aux
  field_simp [hk.ne'] at aux ⊢
  nlinarith only [aux, hk]

/-- A normalized radial taper drops by one in a 0.05ℓ shell whose inner
radius is 0.70ℓ. This is the area factor in the squared magnetic response. -/
theorem bore_coefficient {ℓ : ℝ} (hℓ : 0 < ℓ) :
    2 * (0.70 * ℓ) / (0.05 * ℓ) / ℓ ^ 2 = 28 / ℓ ^ 2 := by
  field_simp
  ring

private theorem negative_primitive {f df : ℝ → ℝ} {t : ℝ} (ht : 0 < t) (start : f 0 = 0)
    (cont : ContinuousOn f (Icc 0 t)) (der : ∀ x ∈ Ioo 0 t, HasDerivAt f (df x) x)
    (sgn : ∀ x ∈ Ioo 0 t, df x < 0) : f t < 0 := by
  obtain ⟨x, hx, eq⟩ := exists_hasDerivAt_eq_slope f df ht cont der
  rw [start, sub_zero, sub_zero] at eq
  have val : f t / t < 0 := eq ▸ sgn x hx
  simpa using (div_lt_iff₀ ht).mp val

/-- A strictly negative fourth derivative at launch and three vanished lower
derivatives imply a measured departure on every positive right prefix. All
derivatives used away from zero are derivatives of the actual observable. -/
theorem every_prefix_departure (F : ℕ → ℝ → ℝ) {T : ℝ}
    (cont : ∀ i ≤ 4, ContinuousOn (F i) (Icc 0 T))
    (der : ∀ i < 4, ∀ x ∈ Ioo 0 T, HasDerivAt (F i) (F (i + 1) x) x)
    (start : ∀ i < 4, F i 0 = 0) (jet : F 4 0 < 0) {U : ℝ} (hU : U ∈ Ioc 0 T) :
    ∃ t ∈ Ioc 0 U, F 0 t < 0 := by
  have hT := hU.1.trans_le hU.2
  obtain ⟨δ, hδ, small⟩ := Metric.continuousWithinAt_iff.mp
    (cont 4 (by norm_num) 0 ⟨le_rfl, hT.le⟩) (-(F 4 0)) (neg_pos.mpr jet)
  let t := min U (δ / 2)
  have ht : 0 < t := lt_min hU.1 (half_pos hδ)
  have tu : t ≤ U := min_le_left _ _
  have td : t < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  have tT := tu.trans hU.2
  have at4 {x : ℝ} (hx : x ∈ Ioc 0 t) : F 4 x < 0 := by
    have ds : dist x 0 < δ := by simpa [Real.dist_eq, abs_of_pos hx.1] using hx.2.trans_lt td
    have v := small ⟨hx.1.le, hx.2.trans tT⟩ ds
    rw [Real.dist_eq] at v
    linarith only [(abs_lt.mp v).2]
  have down (i : ℕ) (hi : i < 4) (low : ∀ x ∈ Ioc 0 t, F (i + 1) x < 0) :
      ∀ x ∈ Ioc 0 t, F i x < 0 := by
    intro x hx
    have xT := hx.2.trans tT
    apply negative_primitive hx.1 (start i hi) ((cont i hi.le).mono (Icc_subset_Icc_right xT))
    · intro y hy
      exact der i hi y ⟨hy.1, hy.2.trans_le xT⟩
    · intro y hy
      exact low y ⟨hy.1, hy.2.le.trans hx.2⟩
  have last := down 3 (by norm_num) (fun _ hx => at4 hx)
  have second := down 2 (by norm_num) last
  have first := down 1 (by norm_num) second
  exact ⟨t, ⟨ht, tu⟩, down 0 (by norm_num) first t ⟨ht, le_rfl⟩⟩

/-- A positive rotation coefficient and a nonzero transverse squared norm
exclude exact equality of the actual magnetic field to the guide on every
positive prefix. The measured scalar is its volume-tested difference. -/
theorem no_frozen_history {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (F : ℕ → ℝ → ℝ) (B : ℝ → X → Space) (H test : X → Space) {T A ε V cost : ℝ}
    (hA : 0 < A) (hε : 0 < ε) (hV : 0 < V) (hcost : 0 < cost)
    (cont : ∀ i ≤ 4, ContinuousOn (F i) (Icc 0 T))
    (der : ∀ i < 4, ∀ x ∈ Ioo 0 T, HasDerivAt (F i) (F (i + 1) x) x)
    (start : ∀ i < 4, F i 0 = 0) (fourth : F 4 0 = -(A / ε) * cost / V)
    (readout : ∀ t ∈ Icc 0 T, F 0 t = (∫ x, ⟪B t x - H x, test x⟫ ∂μ) / V)
    {U : ℝ} (hU : U ∈ Ioc 0 T) : ¬∀ t ∈ Ioc 0 U, ∀ᵐ x ∂μ, B t x = H x := by
  have jet : F 4 0 < 0 := by
    rw [fourth]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos hA hε)) hcost) hV
  obtain ⟨t, ht, obs⟩ := every_prefix_departure F cont der start jet hU
  intro fixed
  have zero : (∫ x, ⟪B t x - H x, test x⟫ ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [fixed t ht] with x hx
    simp [hx]
  rw [readout t ⟨ht.1.le, ht.2.trans hU.2⟩, zero, zero_div] at obs
  exact lt_irrefl _ obs

end PlasmaLean.Design.HarmonicLaunchResponse
