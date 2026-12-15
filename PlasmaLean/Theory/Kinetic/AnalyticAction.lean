/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Kinetic.AbelWell
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-!
# Analyticity of the action (Q-37(b), claim 34, N-220)

Source: "Proofs for PlasmaLean" (15 December 2026), Q-37(b), "Analytic single-well theorem",
pp. 18–19. The action of a well is real analytic at every height where the sublevel length is
analytic. The source splits the integral at a cut `c` below the height and substitutes
`t = c + (h − c)u` in the upper part. We complexify the height.

* `differentiableOn_intervalIntegral`: an interval integral of functions holomorphic on a
  common disc, dominated by an integrable bound, is holomorphic on the half disc (Cauchy
  estimates and the Lipschitz form of differentiation under the integral).
* `analyticAt_real_of_complex`: real parts of holomorphic functions restricted to `ℝ` are real
  analytic.
* `exists_complex_extension`: a function analytic at a real point is the restriction of a
  holomorphic function on a disc (complexify the coefficients of its power series).
* `abel_analyticAt`: if `L` is integrable above `m` and analytic at `h₀ > m`, then `A L` is
  analytic at `h₀`.
* `tail_analyticAt` (claim 33): `h ↦ ∫_m^a d(t)(h − t)^{−3/2} dt` is analytic for `h > a`, so the
  high-lying length difference of `AbelWell.difference_formula` continues analytically
  through `H`.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Real Metric
open scoped Interval

namespace PlasmaLean.Kinetic.AnalyticAction

/-! ### Holomorphic parametric integrals -/

theorem differentiableOn_intervalIntegral {a b : ℝ} {F : ℂ → ℝ → ℂ} {z₀ : ℂ} {r : ℝ}
    (hr : 0 < r) {w : ℝ → ℝ} (hw : IntervalIntegrable w volume a b)
    (hdiff : ∀ t ∈ Ι a b, DifferentiableOn ℂ (fun z => F z t) (ball z₀ (2 * r)))
    (hmeas : ∀ z ∈ ball z₀ (2 * r), AEStronglyMeasurable (F z) (volume.restrict (Ι a b)))
    (hbd : ∀ t ∈ Ι a b, ∀ z ∈ ball z₀ (2 * r), ‖F z t‖ ≤ w t) :
    DifferentiableOn ℂ (fun z => ∫ t in a..b, F z t) (ball z₀ r) := by
  intro z₁ hz₁
  have hz₁' : dist z₁ z₀ < r := hz₁
  have hsub : ∀ z ∈ ball z₁ r, z ∈ ball z₀ (2 * r) := fun z hz => by
    have : dist z z₁ < r := hz
    change dist z z₀ < 2 * r
    linarith [dist_triangle z z₁ z₀]
  -- Cauchy estimate on the half ball
  have hderiv : ∀ t ∈ Ι a b, ∀ z ∈ ball z₁ (r / 2),
      ‖deriv (fun z => F z t) z‖ ≤ w t / (r / 2) := by
    intro t ht z hz
    have hz' : dist z z₁ < r / 2 := hz
    have hcl : closedBall z (r / 2) ⊆ ball z₀ (2 * r) := fun y hy => by
      have : dist y z ≤ r / 2 := hy
      exact hsub y (show dist y z₁ < r by linarith [dist_triangle y z z₁])
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) ?_ ?_
    · exact ((hdiff t ht).mono
        (by rw [closure_ball z (by positivity : r / 2 ≠ 0)]; exact hcl)).diffContOnCl
    · exact fun y hy => hbd t ht y (hcl (sphere_subset_closedBall hy))
  have hw0 : ∀ t ∈ Ι a b, 0 ≤ w t := fun t ht =>
    (norm_nonneg _).trans (hbd t ht z₀ (mem_ball_self (by positivity)))
  have hball : ball z₁ (r / 2) ∈ 𝓝 z₁ := ball_mem_nhds z₁ (by positivity)
  have hdz : ∀ t ∈ Ι a b, ∀ z ∈ ball z₁ (r / 2), DifferentiableAt ℂ (fun z => F z t) z :=
    fun t ht z hz => (hdiff t ht).differentiableAt
      (isOpen_ball.mem_nhds (hsub z (ball_subset_ball (by linarith) hz)))
  -- measurability of the derivative, as a limit of difference quotients
  set h : ℕ → ℂ := fun n => ((r / (n + 2) : ℝ) : ℂ) with hh
  have hh0 : ∀ n, h n ≠ 0 := fun n => by
    simp only [hh, ne_eq, Complex.ofReal_eq_zero]; positivity
  have hhmem : ∀ n, z₁ + h n ∈ ball z₀ (2 * r) := fun n => by
    refine hsub _ ?_
    change dist (z₁ + h n) z₁ < r
    rw [dist_eq_norm, add_sub_cancel_left, hh, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  have htend : Tendsto h atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hh0⟩
    have : Tendsto (fun n : ℕ => r / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa [hh, Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp this
  have hF'meas : AEStronglyMeasurable (fun t => deriv (fun z => F z t) z₁)
      (volume.restrict (Ι a b)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n t => (h n)⁻¹ • (F (z₁ + h n) t - F z₁ t))
      (fun n => ((hmeas _ (hhmem n)).sub (hmeas z₁ (hsub z₁ (mem_ball_self hr)))).const_smul
        (h n)⁻¹) ?_
    rw [ae_restrict_iff' measurableSet_uIoc]
    refine Eventually.of_forall fun t ht => ?_
    exact ((hdz t ht z₁ (mem_ball_self (by positivity))).hasDerivAt.tendsto_slope_zero).comp
      htend
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip
    (F := F) (F' := fun t => deriv (fun z => F z t) z₁) (x₀ := z₁)
    (bound := fun t => w t / (r / 2)) hball
    (by filter_upwards [ball_mem_nhds z₁ hr] with z hz using hmeas z (hsub z hz))
    ((hw.mono_fun' (hmeas z₁ (hsub z₁ (mem_ball_self hr)))) ?_)
    hF'meas ?_ (hw.div_const _) ?_
  · exact key.2.differentiableAt.differentiableWithinAt
  · rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    exact Eventually.of_forall fun t ht => hbd t ht z₁ (hsub z₁ (mem_ball_self hr))
  · refine Eventually.of_forall fun t ht => ?_
    refine (convex_ball z₁ (r / 2)).lipschitzOnWith_of_nnNorm_deriv_le
      (fun z hz => hdz t ht z hz) fun z hz => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_nnabs,
      abs_of_nonneg (div_nonneg (hw0 t ht) (by positivity))]
    exact hderiv t ht z hz
  · exact Eventually.of_forall fun t ht =>
      (hdz t ht z₁ (mem_ball_self (by positivity))).hasDerivAt

/-! ### From complex to real analyticity and back -/

/-- The real part of a holomorphic function, restricted to `ℝ`, is real analytic. -/
theorem analyticAt_real_of_complex {G : ℂ → ℂ} {f : ℝ → ℝ} {x : ℝ}
    (hG : AnalyticAt ℂ G (x : ℂ)) (hf : ∀ᶠ y in 𝓝 x, f y = (G y).re) : AnalyticAt ℝ f x := by
  have h1 : AnalyticAt ℝ G (x : ℂ) := hG.restrictScalars
  have h2 : AnalyticAt ℝ (fun y : ℝ => G y) x :=
    h1.comp (Complex.ofRealCLM.analyticAt x)
  have h3 : AnalyticAt ℝ (fun y : ℝ => (G y).re) x :=
    (Complex.reCLM.analyticAt _).comp h2
  exact h3.congr (hf.mono fun y hy => hy.symm)

/-- **Complex extension.** A function analytic at a real point is, near that point, the
restriction of a function holomorphic on a disc: complexify the coefficients of its power
series. -/
theorem exists_complex_extension {L : ℝ → ℝ} {x : ℝ} (hL : AnalyticAt ℝ L x) :
    ∃ R > 0, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball (x : ℂ) R) ∧
      ∀ t : ℝ, |t - x| < R → G t = L t := by
  obtain ⟨p, r, hp⟩ := hL
  set c : ℕ → ℂ := fun n => (p.coeff n : ℂ) with hc
  set q := FormalMultilinearSeries.ofScalars ℂ c with hq
  have hrad : r ≤ q.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r' hr' => ?_
    obtain ⟨C, -, hC⟩ := p.norm_mul_pow_le_of_lt_radius (hr'.trans_le hp.r_le)
    refine q.le_radius_of_bound C fun n => ?_
    rw [hq, FormalMultilinearSeries.ofScalars_norm, hc, Complex.norm_real,
      ← FormalMultilinearSeries.norm_apply_eq_norm_coef]
    exact hC n
  obtain ⟨R, hR0, hRr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hqpos : 0 < q.radius := hp.r_pos.trans_le hrad
  have hser := (q.hasFPowerSeriesOnBall hqpos).comp_sub (x : ℂ)
  rw [zero_add] at hser
  refine ⟨R, by exact_mod_cast hR0, fun z => q.sum (z - x), ?_, ?_⟩
  · refine hser.differentiableOn.mono fun z hz => ?_
    rw [Metric.mem_eball, edist_dist]
    have : dist z x < R := hz
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg |>.mpr this |>.trans_le
      (by rw [ENNReal.ofReal_coe_nnreal])).trans (hRr.trans_le hrad)
  · intro t ht
    have hmem : (t - x : ℝ) ∈ Metric.eball (0 : ℝ) r := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _) |>.mpr ht |>.trans_le
        (by rw [ENNReal.ofReal_coe_nnreal])).trans hRr
    have hs := (hp.hasSum hmem).mapL Complex.ofRealCLM
    rw [add_sub_cancel] at hs
    have hs' : HasSum (fun n => q n (fun _ => ((t : ℂ) - x))) (L t : ℂ) := by
      refine hs.congr_fun fun n => ?_
      simp only [Complex.ofRealCLM_apply, hq, FormalMultilinearSeries.coeff_ofScalars, hc,
        FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, Complex.ofReal_mul,
        Complex.ofReal_pow, Complex.ofReal_sub]
    exact hs'.tsum_eq

/-! ### The two pieces of the Abel integral, complexified in the height -/

/-- The lower piece `∫_m^c L(t) (z − t)^p dt` (`p = −1/2` for the action). -/
def lowerPiece (p m c : ℝ) (L : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ t in m..c, (L t : ℂ) * (z - t) ^ (p : ℂ)

/-- The upper piece `(z − c)^{1/2} ∫_0^1 G(c + (z − c)u) (1 − u)^{−1/2} du`. -/
def upperPiece (c : ℝ) (G : ℂ → ℂ) (z : ℂ) : ℂ :=
  (z - c) ^ ((1 / 2 : ℝ) : ℂ) *
    ∫ u in (0 : ℝ)..1, G (c + (z - c) * u) * (((1 - u) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)

private theorem re_sub_ge {c h₀ r t : ℝ} {z : ℂ} (hcr : c + 3 * r ≤ h₀) (ht : t ≤ c)
    (hz : z ∈ ball (h₀ : ℂ) (2 * r)) : r ≤ (z - t).re := by
  have h1 : |z.re - h₀| < 2 * r := by
    have := Complex.abs_re_le_norm (z - h₀)
    rw [Complex.sub_re, Complex.ofReal_re] at this
    exact this.trans_lt (mem_ball_iff_norm.mp hz)
  rw [Complex.sub_re, Complex.ofReal_re]
  linarith [(abs_lt.mp h1).1]

private theorem slit_of_re {w : ℂ} {r : ℝ} (hr : 0 < r) (h : r ≤ w.re) : w ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (hr.trans_le h))

theorem lowerPiece_differentiableOn {p m c h₀ r : ℝ} (hp : p ≤ 0) (hmc : m ≤ c) (hr : 0 < r)
    (hcr : c + 3 * r ≤ h₀) {L : ℝ → ℝ} (hL : IntegrableOn L (Ioc m c)) :
    DifferentiableOn ℂ (lowerPiece p m c L) (ball (h₀ : ℂ) r) := by
  have hLi : IntervalIntegrable L volume m c :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hmc).mpr hL
  refine differentiableOn_intervalIntegral
    (F := fun z t => (L t : ℂ) * (z - t) ^ (p : ℂ))
    (w := fun t => ‖L t‖ * r ^ p) hr
    (hLi.norm.mul_const _) (fun t ht z hz => ?_) (fun z hz => ?_) (fun t ht z hz => ?_)
  · rw [uIoc_of_le hmc] at ht
    have hs := slit_of_re hr (re_sub_ge hcr ht.2 hz)
    exact (((differentiableAt_id.sub_const (t : ℂ)).cpow (differentiableAt_const _) hs).const_mul
      (L t : ℂ)).differentiableWithinAt
  · rw [uIoc_of_le hmc]
    refine (Complex.continuous_ofReal.comp_aestronglyMeasurable hL.aestronglyMeasurable).mul ?_
    refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioc
    have hs := slit_of_re hr (re_sub_ge hcr ht.2 hz)
    exact ((continuousAt_const.sub Complex.continuous_ofReal.continuousAt).cpow
      continuousAt_const hs).continuousWithinAt
  · rw [uIoc_of_le hmc] at ht
    have hre := re_sub_ge hcr ht.2 hz
    rw [norm_mul, Complex.norm_cpow_real, Complex.norm_real]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (L t))
    exact Real.rpow_le_rpow_of_nonpos hr (hre.trans (Complex.re_le_norm _)) hp

private theorem affine_mem {c h₀ r u : ℝ} {z : ℂ} (hcr : c + 3 * r ≤ h₀) (hr : 0 < r)
    (hu : u ∈ Icc (0 : ℝ) 1) (hz : z ∈ ball (h₀ : ℂ) (2 * r)) :
    (c : ℂ) + (z - c) * u ∈ closedBall (h₀ : ℂ) (h₀ - c) := by
  have hz' : ‖z - h₀‖ < 2 * r := mem_ball_iff_norm.mp hz
  have e : (c : ℂ) + (z - c) * u - h₀ = (((c - h₀) * (1 - u) : ℝ) : ℂ) + (z - h₀) * u := by
    push_cast; ring
  rw [mem_closedBall, dist_eq_norm, e]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hu.1,
    abs_of_nonpos (by linarith : c - h₀ ≤ 0),
    abs_of_nonneg (by linarith [hu.2] : (0 : ℝ) ≤ 1 - u)]
  nlinarith [hu.1, hu.2, norm_nonneg (z - h₀)]

theorem upperPiece_differentiableOn {c h₀ r R : ℝ} (hr : 0 < r) (hcr : c + 3 * r ≤ h₀)
    (hR : h₀ - c < R) {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball (h₀ : ℂ) R)) :
    DifferentiableOn ℂ (upperPiece c G) (ball (h₀ : ℂ) r) := by
  have hsub : closedBall (h₀ : ℂ) (h₀ - c) ⊆ ball (h₀ : ℂ) R := closedBall_subset_ball hR
  obtain ⟨M, hM⟩ := (isCompact_closedBall (h₀ : ℂ) (h₀ - c)).exists_bound_of_continuousOn
    (hG.continuousOn.mono hsub)
  have hker : IntervalIntegrable (fun u : ℝ => (1 - u) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 1) (b := 0)
      (show (-1 : ℝ) < -(1 / 2) by norm_num)).comp_sub_left 1
    simpa only [sub_self, sub_zero] using this
  have hint : DifferentiableOn ℂ (fun z => ∫ u in (0 : ℝ)..1,
      G (c + (z - c) * u) * (((1 - u) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) (ball (h₀ : ℂ) r) := by
    refine differentiableOn_intervalIntegral (w := fun u => M * (1 - u) ^ (-(1 / 2 : ℝ))) hr
      (hker.const_mul M) (fun u hu z hz => ?_) (fun z hz => ?_) (fun u hu z hz => ?_)
    · rw [uIoc_of_le zero_le_one] at hu
      have hmem := hsub (affine_mem hcr hr (Ioc_subset_Icc_self hu) hz)
      have hd := (hG.differentiableAt (isOpen_ball.mem_nhds hmem)).comp z
        (((differentiableAt_id.sub_const (c : ℂ)).mul_const (u : ℂ)).const_add (c : ℂ))
      exact (hd.mul_const _).differentiableWithinAt
    · rw [uIoc_of_le zero_le_one]
      refine AEStronglyMeasurable.mul ?_ (Complex.measurable_ofReal.comp
        (by fun_prop : Measurable fun u : ℝ => (1 - u) ^ (-(1 / 2 : ℝ)))).aestronglyMeasurable
      refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioc
      have hmem := hsub (affine_mem hcr hr (Ioc_subset_Icc_self hu) hz)
      exact (ContinuousAt.comp (g := G) (f := fun u : ℝ => (c : ℂ) + (z - c) * u)
        (hG.continuousOn.continuousAt (isOpen_ball.mem_nhds hmem))
        (by fun_prop : Continuous fun u : ℝ => (c : ℂ) + (z - c) * u).continuousAt
        ).continuousWithinAt
    · rw [uIoc_of_le zero_le_one] at hu
      have hmem := affine_mem hcr hr (Ioc_subset_Icc_self hu) hz
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (by linarith [hu.2]) _)]
      exact mul_le_mul_of_nonneg_right (hM _ hmem) (Real.rpow_nonneg (by linarith [hu.2]) _)
  refine DifferentiableOn.mul (fun z hz => ?_) hint
  have hz2 : z ∈ ball (h₀ : ℂ) (2 * r) := ball_subset_ball (by linarith) hz
  have hs := slit_of_re hr (re_sub_ge (t := c) hcr le_rfl hz2)
  exact ((differentiableAt_id.sub_const (c : ℂ)).cpow (differentiableAt_const _)
    hs).differentiableWithinAt

/-! ### Back on the real line -/

theorem lowerPiece_real {p m c y : ℝ} (hmc : m ≤ c) (hcy : c < y) (L : ℝ → ℝ) :
    lowerPiece p m c L y = ((∫ t in m..c, L t * (y - t) ^ p : ℝ) : ℂ) := by
  rw [lowerPiece, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hmc] at ht
  rw [Complex.ofReal_mul, Complex.ofReal_cpow (by linarith [ht.2]), Complex.ofReal_sub]

/-- The substitution `t = c + (y − c)u`. -/
theorem subst_real {c y : ℝ} (hcy : c < y) (L : ℝ → ℝ) :
    (y - c) ^ (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, L (c + (y - c) * u) * (1 - u) ^ (-(1 / 2 : ℝ)) =
      ∫ t in c..y, L t * (y - t) ^ (-(1 / 2 : ℝ)) := by
  have hyc : 0 < y - c := by linarith
  set f : ℝ → ℝ := fun t => L t * (1 - (t - c) / (y - c)) ^ (-(1 / 2 : ℝ)) with hf
  have hsub := intervalIntegral.integral_comp_mul_add (f := f) (a := 0) (b := 1) hyc.ne' c
  rw [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at hsub
  have e1 : ∫ u in (0 : ℝ)..1, L (c + (y - c) * u) * (1 - u) ^ (-(1 / 2 : ℝ)) =
      ∫ u in (0 : ℝ)..1, f ((y - c) * u + c) := by
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [hf]
    rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hyc.ne', add_comm]
  have e2 : ∫ t in c..y, f t =
      (y - c) ^ (1 / 2 : ℝ) * ∫ t in c..y, L t * (y - t) ^ (-(1 / 2 : ℝ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hcy.le] at ht
    simp only [hf]
    rw [show 1 - (t - c) / (y - c) = (y - t) / (y - c) by field_simp; ring,
      Real.div_rpow (by linarith [ht.2]) hyc.le, Real.rpow_neg hyc.le]
    simp only [div_eq_mul_inv, inv_inv]
    ring
  rw [e1, hsub, e2, ← mul_assoc, ← mul_assoc]
  have hs : (y - c) ^ (1 / 2 : ℝ) * (y - c)⁻¹ * (y - c) ^ (1 / 2 : ℝ) = 1 := by
    rw [mul_right_comm, ← Real.rpow_add hyc]
    norm_num
    exact mul_inv_cancel₀ hyc.ne'
  rw [hs, one_mul]

/-! ### Analyticity of the Abel transform -/

/-- **`A L` is analytic wherever `L` is.** If `L` is integrable on `(m, h₀]` and analytic at
`h₀ > m`, then `A L` is analytic at `h₀`. -/
theorem abel_analyticAt {m h₀ : ℝ} (hmh : m < h₀) {L : ℝ → ℝ} (hLi : IntegrableOn L (Ioc m h₀))
    (hLa : AnalyticAt ℝ L h₀) : AnalyticAt ℝ (AbelWell.A m L) h₀ := by
  obtain ⟨R, hR, G, hGd, hGL⟩ := exists_complex_extension hLa
  set c := max (h₀ - R / 2) ((m + h₀) / 2) with hc
  have hmc : m ≤ c := le_max_of_le_right (by linarith)
  have hch : c < h₀ := max_lt (by linarith) (by linarith)
  have hcR : h₀ - c < R := by have := le_max_left (h₀ - R / 2) ((m + h₀) / 2); linarith
  set r := (h₀ - c) / 3 with hrdef
  have hr : 0 < r := by rw [hrdef]; linarith
  have hcr : c + 3 * r ≤ h₀ := by rw [hrdef]; linarith
  have hd : DifferentiableOn ℂ (fun z => lowerPiece (-(1 / 2)) m c L z + upperPiece c G z)
      (ball (h₀ : ℂ) r) :=
    (lowerPiece_differentiableOn (by norm_num) hmc hr hcr
      (hLi.mono_set (Ioc_subset_Ioc_right hch.le))).add
      (upperPiece_differentiableOn hr hcr hcR hGd)
  refine analyticAt_real_of_complex (hd.analyticAt (ball_mem_nhds _ hr)) ?_
  filter_upwards [Ioo_mem_nhds (show h₀ - r < h₀ by linarith) (show h₀ < h₀ + r by linarith)]
    with y hy
  have hcy : c < y := by linarith [hy.1]
  -- `L` agrees with `G` on the relevant real points
  have hLG : ∀ t ∈ Icc c y, G t = L t := fun t ht => hGL t (by
    rw [abs_lt]; constructor <;> linarith [ht.1, ht.2, hy.2])
  have hupper : upperPiece c G y = (((y - c) ^ (1 / 2 : ℝ) *
      ∫ u in (0 : ℝ)..1, L (c + (y - c) * u) * (1 - u) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [upperPiece, Complex.ofReal_mul, ← intervalIntegral.integral_ofReal,
      Complex.ofReal_cpow (by linarith), Complex.ofReal_sub]
    congr 1
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le zero_le_one] at hu
    have hmem : c + (y - c) * u ∈ Icc c y := ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    rw [Complex.ofReal_mul, ← hLG _ hmem]
    push_cast
    ring_nf
  rw [lowerPiece_real hmc hcy, hupper, subst_real hcy, ← Complex.ofReal_add, Complex.ofReal_re]
  -- `A m L y` splits at `c`
  have hLc : ContinuousOn L (Icc c y) := by
    have hcont : ContinuousOn (fun t : ℝ => (G t).re) (Icc c y) := by
      refine Complex.continuous_re.comp_continuousOn ?_
      refine hGd.continuousOn.comp Complex.continuous_ofReal.continuousOn fun t ht => ?_
      have := hGL t; rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      rw [abs_lt]; constructor <;> linarith [ht.1, ht.2, hy.2]
    exact hcont.congr fun t ht => by
      change L t = (G t).re; rw [hLG t ht, Complex.ofReal_re]
  have i1 : IntervalIntegrable (fun t => L t / √(y - t)) volume m c := by
    have hL1 : IntervalIntegrable L volume m c := (intervalIntegrable_iff_integrableOn_Ioc_of_le
      hmc).mpr (hLi.mono_set (Ioc_subset_Ioc_right hch.le))
    refine (hL1.mul_continuousOn (g := fun t => 1 / √(y - t)) fun t ht => ?_).congr ?_
    · rw [uIcc_of_le hmc] at ht
      have : 0 < √(y - t) := Real.sqrt_pos.mpr (by linarith [ht.2])
      exact (continuousAt_const.div (continuousAt_const.sub continuousAt_id).sqrt
        this.ne').continuousWithinAt
    · exact fun t _ => mul_one_div _ _
  have i2 : IntervalIntegrable (fun t => L t / √(y - t)) volume c y := by
    simpa only [mul_one_div, mul_comm] using
      (MirrorSublevelInverse.kernel_intervalIntegrable (h := y) hcy.le le_rfl).continuousOn_mul
        (by rwa [uIcc_of_le hcy.le])
  change ∫ t in m..y, L t / √(y - t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  congr 1
  · refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hmc] at ht
    rw [← MirrorSublevelInverse.kernel_eq_rpow (by linarith [ht.2]), mul_one_div]
  · refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hcy.le] at ht
    rw [← MirrorSublevelInverse.kernel_eq_rpow ht.2, mul_one_div]

/-- **The high-lying difference continues analytically through `H`** (claim 33). For `d`
integrable on `[m, a]`, the function `h ↦ ∫_m^a d(t) (h − t)^{−3/2} dt`, which equals
`−√2 π (L₁ − L₂)(h)` on `(a, H)` by `AbelWell.difference_formula`, is real analytic at every
`h₀ > a`. -/
theorem tail_analyticAt {m a h₀ : ℝ} (hma : m ≤ a) (hah : a < h₀) {d : ℝ → ℝ}
    (hd : IntegrableOn d (Ioc m a)) :
    AnalyticAt ℝ (fun h => ∫ t in m..a, d t * (h - t) ^ (-(3 / 2 : ℝ))) h₀ := by
  set r := (h₀ - a) / 3 with hrdef
  have hr : 0 < r := by rw [hrdef]; linarith
  have hd' := lowerPiece_differentiableOn (p := -(3 / 2)) (h₀ := h₀) (by norm_num) hma hr
    (by rw [hrdef]; linarith) hd
  refine analyticAt_real_of_complex (hd'.analyticAt (ball_mem_nhds _ hr)) ?_
  filter_upwards [lt_mem_nhds hah] with y hy
  rw [lowerPiece_real hma hy, Complex.ofReal_re]

end PlasmaLean.Kinetic.AnalyticAction
