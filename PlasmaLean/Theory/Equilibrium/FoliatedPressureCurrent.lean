/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-! # Signed pressure balance and the poloidal current crossing a ribbon

The two current functions are full marked periods of the physical field
divided by μ₀. The longitude need not bound a disk in the plasma; its
difference across two surfaces is the signed ribbon current. -/

public section
noncomputable section

namespace PlasmaLean.Equilibrium.FoliatedPressureCurrent

open MeasureTheory Set

/-- Average the normal force against the invariant leaf probability.
L and M are the longitudinal and meridional current derivatives, z and
θ the angular components of the field. The exact derivative term has
zero integral by tangential divergence. -/
theorem leaf_average {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    (z θ exactTerm : X → ℝ) (L M dp : ℝ)
    (hz : Integrable z ν) (hθ : Integrable θ ν) (he : Integrable exactTerm ν)
    (invariant : ∫ x, exactTerm x ∂ν = 0)
    (force : ∀ᵐ x ∂ν, L * z x + M * θ x + exactTerm x = -(2 * Real.pi) * dp)
    (forward : 0 < ∫ x, z x ∂ν) :
    L + ((∫ x, θ x ∂ν) / (∫ x, z x ∂ν)) * M = -(2 * Real.pi) * dp / (∫ x, z x ∂ν) := by
  have h := integral_congr_ae force
  have hsum : Integrable (fun x => L * z x + M * θ x) ν := (hz.const_mul L).add (hθ.const_mul M)
  rw [integral_add hsum he,
    integral_add (hz.const_mul L) (hθ.const_mul M), integral_const_mul, integral_const_mul,
    invariant, integral_const] at h
  simp [Measure.real] at h
  field_simp [forward.ne']
  linarith

/-- The lab longitude satisfies z≤Bmax/Rmin, yielding a local lower
bound on the signed combination of current derivatives as p decreases. -/
theorem pointwise_demand {z dp dG dI ι R B : ℝ} (hz : 0 < z) (hR : 0 < R) (hB : 0 < B)
    (speed : z ≤ B / R) (dropping : dp ≤ 0)
    (balance : dG + ι * dI = -(2 * Real.pi) * dp / z) :
    (2 * Real.pi * R / B) * (-dp) ≤ dG + ι * dI := by
  rw [balance]
  have hs := (le_div_iff₀ hR).mp speed
  have hc : 2 * Real.pi * R / B ≤ 2 * Real.pi / z := by
    rw [div_le_div_iff₀ hB hz]
    nlinarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * Real.pi by positivity)]
  simpa only [div_eq_mul_inv] using (show (2 * Real.pi * R / B) * (-dp) ≤ -(2 * Real.pi) * dp / z by
    calc
      _ ≤ (2 * Real.pi / z) * (-dp) := mul_le_mul_of_nonneg_right hc (neg_nonneg.mpr dropping)
      _ = _ := by ring)

/-- Signed integrated pressure demand. The meridional contribution is
integrated by parts so no derivative bound on the permitted current is
needed. Inputs are scalar profiles on a closed interval of leaf labels. -/
theorem integrated_demand {a b C : ℝ} (hab : a ≤ b)
    (p G I ι dp dG dI dι : ℝ → ℝ)
    (hp : ∀ t ∈ Icc a b, HasDerivAt p (dp t) t)
    (hG : ∀ t ∈ Icc a b, HasDerivAt G (dG t) t)
    (hI : ∀ t ∈ Icc a b, HasDerivAt I (dI t) t)
    (hι : ∀ t ∈ Icc a b, HasDerivAt ι (dι t) t)
    (cp : Continuous dp) (cG : Continuous dG) (cI : Continuous dI) (cι : Continuous dι)
    (demand : ∀ t ∈ Icc a b, C * (-dp t) ≤ dG t + ι t * dI t) :
    C * (p a - p b) ≤ G b - G a + (ι b * I b - ι a * I a) - ∫ t in a..b, dι t * I t := by
  have hpc : ∫ t in a..b, dp t = p b - p a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (by simpa [uIcc_of_le hab] using hp)
      (cp.intervalIntegrable _ _)
  have hGc : ∫ t in a..b, dG t = G b - G a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (by simpa [uIcc_of_le hab] using hG)
      (cG.intervalIntegrable _ _)
  have hi : ContinuousOn I (uIcc a b) :=
    HasDerivAt.continuousOn (by simpa [uIcc_of_le hab] using hI)
  have hw : ContinuousOn ι (uIcc a b) :=
    HasDerivAt.continuousOn (by simpa [uIcc_of_le hab] using hι)
  have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hw hi
    (fun t ht => hι t (by rw [min_eq_left hab, max_eq_right hab] at ht; exact mem_Icc_of_Ioo ht))
    (fun t ht => hI t (by rw [min_eq_left hab, max_eq_right hab] at ht; exact mem_Icc_of_Ioo ht))
    (cι.intervalIntegrable _ _) (cI.intervalIntegrable _ _)
  have it : IntervalIntegrable (fun t => ι t * dI t) volume a b :=
    (hw.mul cI.continuousOn).intervalIntegrable
  have inequality := intervalIntegral.integral_mono_on (f := fun t => C * (-dp t)) hab
    ((continuous_const.mul cp.neg).intervalIntegrable a b)
    ((cG.intervalIntegrable _ _).add it) demand
  rw [intervalIntegral.integral_add (cG.intervalIntegrable _ _) it, hGc, parts,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, hpc] at inequality
  linarith

/-- A bound on the complete meridional current profile costs its two
endpoint transforms and the integral of |ι'|, the variation for C¹ ι. -/
theorem signed_current_cap {a b C drop ribbon cap : ℝ} (hab : a ≤ b)
    (I ι dι : ℝ → ℝ) (hi : Continuous I) (hd : Continuous dι)
    (bound : ∀ t ∈ Icc a b, |I t| ≤ cap)
    (signed : C * drop ≤ ribbon + (ι b * I b - ι a * I a) - ∫ t in a..b, dι t * I t) :
    C * drop ≤ ribbon + cap * (|ι b| + |ι a| + ∫ t in a..b, |dι t|) := by
  have ha := bound a ⟨le_rfl, hab⟩
  have hb := bound b ⟨hab, le_rfl⟩
  have hac := mul_le_mul_of_nonneg_left ha (abs_nonneg (ι a))
  have hbc := mul_le_mul_of_nonneg_left hb (abs_nonneg (ι b))
  rw [← abs_mul] at hac hbc
  have hnorm := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (f := fun t => dι t * I t) hab
  have hint := intervalIntegral.integral_mono_on (μ := volume)
    (f := fun t => |dι t * I t|) (g := fun t => cap * |dι t|) hab
    ((hd.mul hi).abs.intervalIntegrable a b)
    ((continuous_const.mul hd.abs).intervalIntegrable a b) (fun t ht =>
      show |dι t * I t| ≤ cap * |dι t| by
        rw [abs_mul, mul_comm cap]
        exact mul_le_mul_of_nonneg_left (bound t ht) (abs_nonneg _))
  rw [intervalIntegral.integral_const_mul] at hint
  linarith only [signed, hbc, le_abs_self (ι b * I b), hac,
    neg_le_abs (ι a * I a), neg_le_abs (∫ t in a..b, dι t * I t), hnorm, hint]

/-- Absolute-allowance version when the sign of the ribbon current is unknown. -/
theorem finite_current_cap {a b C drop ribbon cap : ℝ} (hab : a ≤ b)
    (I ι dι : ℝ → ℝ) (hi : Continuous I) (hd : Continuous dι)
    (bound : ∀ t ∈ Icc a b, |I t| ≤ cap)
    (signed : C * drop ≤ ribbon + (ι b * I b - ι a * I a) - ∫ t in a..b, dι t * I t) :
    C * drop ≤ |ribbon| + cap * (|ι b| + |ι a| + ∫ t in a..b, |dι t|) :=
  (signed_current_cap hab I ι dι hi hd bound signed).trans
    (add_le_add_left (le_abs_self ribbon) _)

/-- Equal longitudinal periods and zero meridional current exclude a
strict pressure drop when the positive field speed coefficient is bounded. -/
theorem equal_periods_exclude {C drop ΔG : ℝ} (hC : 0 < C) (hdrop : 0 < drop)
    (equal : ΔG = 0) (demand : C * drop ≤ ΔG) : False := by
  linarith [mul_pos hC hdrop]

/-- On an annulus with constant meridional period, a continuous positive
full-turn clock and a strictly positive monotone pressure drop force a
strict rise in the longitudinal period. No amplitude or radius cap enters. -/
theorem longitudinal_strict_rise {a b : ℝ} (hab : a ≤ b)
    (p G dp dG z : ℝ → ℝ)
    (hp : ∀ t ∈ Icc a b, HasDerivAt p (dp t) t)
    (hG : ∀ t ∈ Icc a b, HasDerivAt G (dG t) t)
    (cp : Continuous dp) (cG : Continuous dG) (cz : ContinuousOn z (Icc a b))
    (forward : ∀ t ∈ Icc a b, 0 < z t) (dropping : ∀ t ∈ Icc a b, dp t ≤ 0)
    (balance : ∀ t ∈ Icc a b, dG t = -(2 * Real.pi) * dp t / z t)
    (drop : p b < p a) : G a < G b := by
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) cz
  have hz := forward m hm
  let C := 2 * Real.pi * 1 / z m
  have demand (t : ℝ) (ht : t ∈ Icc a b) : C * (-dp t) ≤ dG t + 0 * 0 :=
    pointwise_demand (forward t ht) zero_lt_one hz (by simpa using hmax ht)
      (dropping t ht) (by simpa using balance t ht)
  have zeroDeriv (t : ℝ) (_ : t ∈ Icc a b) := hasDerivAt_const t (0 : ℝ)
  have h := integrated_demand hab p G (fun _ => 0) (fun _ => 0) dp dG
    (fun _ => 0) (fun _ => 0) hp hG zeroDeriv zeroDeriv cp cG
    continuous_const continuous_const demand
  simp only [mul_zero, sub_self, add_zero, intervalIntegral.integral_zero, sub_zero] at h
  have hC : 0 < C := by dsimp [C]; positivity
  linarith only [h, mul_pos hC (sub_pos.mpr drop)]

/-- The same integer winding periods contribute a common current term
on two closed field lines. Different field times then force a nonzero
pointwise force-error budget for an active pressure gradient. -/
theorem rational_period_residual {μ dp current T₁ T₂ error : ℝ}
    (hμ : 0 ≤ μ) (h₁ : 0 < T₁) (h₂ : 0 < T₂)
    (line₁ : |current + μ * dp * T₁| ≤ T₁ * error)
    (line₂ : |current + μ * dp * T₂| ≤ T₂ * error) :
    μ * |dp| * |T₁ - T₂| / (T₁ + T₂) ≤ error := by
  apply (div_le_iff₀ (add_pos h₁ h₂)).mpr
  calc
    μ * |dp| * |T₁ - T₂| = |μ * dp * (T₁ - T₂)| := by rw [abs_mul, abs_mul, abs_of_nonneg hμ]
    _ = |(current + μ * dp * T₁) - (current + μ * dp * T₂)| := by congr 1; ring
    _ ≤ |current + μ * dp * T₁| + |current + μ * dp * T₂| := abs_sub _ _
    _ ≤ error * (T₁ + T₂) := by linarith only [line₁, line₂]

/-- A full-device numerical lower bound in amperes from four billion
metres of minimum cylindrical radius, 5 T, and 320 kPa of pressure drop.
Its required inequality applies either to the signed zero-current ribbon
or to the current-plus-variation allowance on a smooth foliation. -/
theorem nominal_demand {R B drop allowance : ℝ} (hR : 4000000000 ≤ R)
    (hB : 0 < B) (hBmax : B ≤ 5) (hp : 320000 ≤ drop)
    (required : (2 * Real.pi * R / B) * drop ≤ allowance) :
    1600000000000000 < allowance := by
  have hpi := Real.pi_gt_d2
  have hnum : (1600000000000000 : ℝ) * B < 2 * Real.pi * R * drop := by
    calc
      _ ≤ 1600000000000000 * 5 := by gcongr
      _ < 2 * (3.14 : ℝ) * 4000000000 * 320000 := by norm_num
      _ ≤ _ := by gcongr
  have h := (lt_div_iff₀ hB).mpr hnum
  have ltBound : (1600000000000000 : ℝ) < (2 * Real.pi * R / B) * drop := by
    convert h using 1
    ring
  exact ltBound.trans_le required

/-- With matched cut flux, the guide cross term equals its magnetic norm.
Here G is the longitudinal magnetic period divided by 2π, density is z
times the leaf volume density, and rate = −p'/z. The two marked period
integrals come from leaf cancellation and the closed guide class.
Integrating the actual period derivative on every prefix gives the
quadratic field-change cost, allowing a free outer period. -/
theorem fixed_flux_quadratic_cost {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ν : Measure X) (B H : X → V)
    {a b μ : ℝ} (hab : a ≤ b) (G density rate : ℝ → ℝ)
    (cG : Continuous G) (cd : Continuous density) (cr : Continuous rate)
    (b2 : Integrable (fun x => ‖B x‖ ^ 2) ν) (h2 : Integrable (fun x => ‖H x‖ ^ 2) ν)
    (bh : Integrable (fun x => inner ℝ (B x) (H x)) ν)
    (magnetic : (∫ x, ‖B x‖ ^ 2 ∂ν) = ∫ t in a..b, G t * density t)
    (guide : (∫ x, inner ℝ (B x) (H x) ∂ν) = ∫ t in a..b, G a * density t)
    (flux : (∫ x, inner ℝ (B x) (H x) ∂ν) = ∫ x, ‖H x‖ ^ 2 ∂ν)
    (force : ∀ t ∈ Icc a b, HasDerivAt G (μ * rate t) t) :
    (∫ x, ‖B x - H x‖ ^ 2 ∂ν) =
      μ * ∫ t in a..b, density t * ∫ s in a..t, rate s := by
  have subInt : Integrable (fun x => ‖B x‖ ^ 2 - 2 * inner ℝ (B x) (H x)) ν :=
    b2.sub (bh.const_mul 2)
  simp_rw [norm_sub_sq_real]
  rw [integral_add subInt h2, integral_sub b2 (bh.const_mul 2), integral_const_mul, ← flux]
  rw [show (∫ x, ‖B x‖ ^ 2 ∂ν) - 2 * (∫ x, inner ℝ (B x) (H x) ∂ν) +
      (∫ x, inner ℝ (B x) (H x) ∂ν) =
      (∫ x, ‖B x‖ ^ 2 ∂ν) - (∫ x, inner ℝ (B x) (H x) ∂ν) by ring]
  rw [magnetic, guide,
    ← intervalIntegral.integral_sub (f := fun t => G t * density t)
      (g := fun t => G a * density t) ((cG.mul cd).intervalIntegrable a b)
      ((continuous_const.mul cd).intervalIntegrable a b), ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hab] at ht
  have segment : (∫ s in a..t, μ * rate s) = G t - G a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => by
      rw [uIcc_of_le ht.1] at hs
      exact force s ⟨hs.1, hs.2.trans ht.2⟩)
      ((continuous_const.mul cr).intervalIntegrable a t)
  rw [intervalIntegral.integral_const_mul] at segment
  change G t * density t - G a * density t = μ * (density t * _)
  linear_combination -(density t) * segment

/-- An upper clock bound gives a lower bound on the primitive of −p'/z
over every prefix of the pressure annulus. -/
theorem pressure_clock_prefix {a b upper : ℝ} (hab : a ≤ b)
    (p dp z : ℝ → ℝ) (cp : Continuous dp)
    (rate : Continuous (fun s => -dp s / z s))
    (hp : ∀ t ∈ Icc a b, HasDerivAt p (dp t) t)
    (sign : ∀ t ∈ Icc a b, dp t ≤ 0)
    (clock : ∀ t ∈ Icc a b, 0 < z t ∧ z t ≤ upper) :
    (p a - p b) / upper ≤ ∫ s in a..b, -dp s / z s := by
  have h := intervalIntegral.integral_mono_on (μ := volume)
    (f := fun s => -dp s / upper) (g := fun s => -dp s / z s) hab
    ((cp.neg.div_const upper).intervalIntegrable a b) (rate.intervalIntegrable a b)
    (fun s hs => div_le_div_of_nonneg_left (neg_nonneg.mpr (sign s hs))
      (clock s hs).1 (clock s hs).2)
  have eval : (∫ s in a..b, dp s) = p b - p a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (by simpa [uIcc_of_le hab] using hp)
      (cp.intervalIntegrable _ _)
  rw [intervalIntegral.integral_div, intervalIntegral.integral_neg, eval] at h
  simpa only [neg_sub] using h

/-- Integrate the prefix estimate against actual positive forward-field
and volume weights. A pressure deficit over positive volume forces a
square-norm field change even when the outer circulation can vary. -/
theorem fixed_flux_pressure_floor {a b μ lower upper cost : ℝ} (hab : a ≤ b)
    (hμ : 0 ≤ μ) (hl : 0 ≤ lower) (hu : 0 < upper) (z W deficit rate : ℝ → ℝ)
    (clock : ∀ t ∈ Icc a b, lower ≤ z t)
    (volumeWeight : ∀ t ∈ Icc a b, 0 ≤ W t) (drop : ∀ t ∈ Icc a b, 0 ≤ deficit t)
    (segments : ∀ t ∈ Icc a b, deficit t / upper ≤ ∫ s in a..t, rate s)
    (hDrop : IntervalIntegrable (fun t => W t * deficit t) volume a b)
    (hWork : IntervalIntegrable (fun t => z t * W t * ∫ s in a..t, rate s) volume a b)
    (work : cost = μ * ∫ t in a..b, z t * W t * ∫ s in a..t, rate s) :
    μ * (lower / upper) * (∫ t in a..b, W t * deficit t) ≤ cost := by
  rw [work, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hμ
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hab (hDrop.const_mul (lower / upper)) hWork
  intro t ht
  have hseg := segments t ht
  have hdef := div_nonneg (drop t ht) hu.le
  calc
    (lower / upper) * (W t * deficit t) = (lower * W t) * (deficit t / upper) := by ring
    _ ≤ (lower * W t) * ∫ s in a..t, rate s :=
      mul_le_mul_of_nonneg_left hseg (mul_nonneg hl (volumeWeight t ht))
    _ ≤ (z t * W t) * ∫ s in a..t, rate s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (clock t ht)
        (volumeWeight t ht)) (hdef.trans hseg)

end PlasmaLean.Equilibrium.FoliatedPressureCurrent
