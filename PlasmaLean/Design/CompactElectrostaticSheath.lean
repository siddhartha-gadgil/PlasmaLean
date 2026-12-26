/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic

/-!
# A grounded electrostatic first-flight bound

The radial barrier applies in a three-dimensional exterior tangent annulus.
Given the geometric Poisson estimate and a transported thermal envelope,
the cumulative-field comparison gives an a priori pulse-local field ceiling.
-/

public section
namespace PlasmaLean.Design.CompactElectrostaticSheath

open Set

/-- The radial solution of -ΔW=F with zero inner and U outer boundary values
on the three-dimensional annulus from radius r to radius 2r. -/
noncomputable def barrier (r U F s : ℝ) : ℝ :=
  (2 * U + F * r ^ 2) * (1 - r / s) + F * (r ^ 2 - s ^ 2) / 6

theorem barrier_endpoints {r U F : ℝ} (hr : 0 < r) :
    barrier r U F r = 0 ∧ barrier r U F (2 * r) = U := by
  unfold barrier
  constructor <;> field_simp [hr.ne'] <;> ring

/-- Deficit from the inner tangent line, with both remainders nonnegative. -/
theorem barrier_linear {r s U F : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hU : 0 ≤ U) (hF : 0 ≤ F) :
    barrier r U F s ≤ (2 * U / r + 2 * F * r / 3) * (s - r) := by
  have hi : (2 * U / r + 2 * F * r / 3) * (s - r) - barrier r U F s =
      (2 * U + F * r ^ 2) * (s - r) ^ 2 / (r * s) + F * (s - r) ^ 2 / 6 := by
    unfold barrier
    field_simp
    ring
  have h := show 0 ≤ (2 * U + F * r ^ 2) * (s - r) ^ 2 / (r * s) + F * (s - r) ^ 2 / 6 by positivity
  linarith only [h, hi]

/-- The slab and exterior-ball length scales in a sufficiently weakly shaped
cell bound the three-dimensional Dirichlet gradient coefficient by 11ℓ. -/
theorem geometry_coefficient {a ℓ : ℝ} (hℓ : 0 < ℓ) (ha : 0 ≤ a)
    (hmax : a ≤ 5 * ℓ / 4) :
    3 * (a ^ 2 / (ℓ / 2) + 2 * (ℓ / 2) / 3) + 3 * a / 8 ≤ 11 * ℓ := by
  have hs := pow_le_pow_left₀ ha hmax 2
  have hl := mul_le_mul_of_nonneg_right hmax hℓ.le
  field_simp [hℓ]
  nlinarith only [hs, hl, sq_nonneg ℓ]

/-- Exponential comparison for a time-integrated electric field. The derivative
bound only concerns the open flight interval; both endpoints are supplied by
continuity. -/
theorem exp_budget {T b K : ℝ} (hb : 0 ≤ b) {A G : ℝ → ℝ}
    (hzero : A 0 = 0) (hc : ContinuousOn A (Icc 0 T))
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt A (G s) s)
    (hf : ∀ s ∈ Ioo 0 T, G s ≤ K * Real.exp (b * A s))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    1 - b * K * t ≤ Real.exp (-(b * A t)) := by
  let f := fun s => Real.exp (-(b * A s))
  have hd' (s : ℝ) (hs : s ∈ Ioo 0 T) :
      HasDerivAt f (Real.exp (-(b * A s)) * (-(b * G s))) s :=
    (((hd s hs).const_mul b).neg).exp
  have hi (s : ℝ) (hs : s ∈ interior (Icc 0 T)) : s ∈ Ioo 0 T := by
    simpa only [interior_Icc] using hs
  have df (s : ℝ) (hs : s ∈ interior (Icc 0 T)) : -b * K ≤ deriv f s := by
    rw [(hd' s (hi s hs)).deriv]
    have h := mul_le_mul_of_nonneg_left (hf s (hi s hs)) (Real.exp_nonneg (-(b * A s)))
    have hprod : Real.exp (-(b * A s)) * (K * Real.exp (b * A s)) = K := by
      rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [hprod] at h
    nlinarith only [mul_le_mul_of_nonneg_left h hb]
  have ht0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hm := (convex_Icc 0 T).mul_sub_le_image_sub_of_le_deriv
    (f := f) (C := -b * K) (Real.continuous_exp.comp_continuousOn
      ((continuousOn_const.mul hc).neg))
    (fun s hs => (hd' s (hi s hs)).differentiableAt.differentiableWithinAt)
    df 0 ht0 t ht ht.1
  simp only [f, hzero, mul_zero, neg_zero, Real.exp_zero, sub_zero] at hm
  linarith only [hm]

/-- Once 1-bKt is positive, compare the instantaneous field to the rational
majorant using the cumulative-field inequality. -/
theorem field_ceiling {A b K t G : ℝ} (hK : 0 ≤ K) (hden : 0 < 1 - b * K * t)
    (hm : 1 - b * K * t ≤ Real.exp (-(b * A))) (hg : G ≤ K * Real.exp (b * A)) :
    G ≤ K / (1 - b * K * t) := by
  have hmul := mul_le_mul_of_nonneg_right hm (Real.exp_nonneg (b * A))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  apply hg.trans
  apply (le_div_iff₀ hden).2
  nlinarith only [mul_le_mul_of_nonneg_left hmul hK]

/-- SI comparison through the slowest ion flight. K in V/m, t in seconds,
b in (V s/m)⁻¹. -/
theorem nominal_field {b K t : ℝ} (hb' : b ≤ 20000) (hK : 0 ≤ K)
    (hK' : K ≤ 390000) (ht : 0 ≤ t) (ht' : t ≤ 2.4e-12) :
    0.981 < 1 - b * K * t ∧ K / (1 - b * K * t) < 400000 := by
  have h : b * K * t ≤ 20000 * 390000 * 2.4e-12 := by gcongr
  have hp : 0.981 < 1 - b * K * t := by linarith only [h]
  refine ⟨hp, (div_lt_iff₀ (by linarith only [hp])).2 ?_⟩
  linarith only [hp, hK']

/-- Outward bounds on the coefficients of the actual packet through eps=2^-41,
with angular indices at most 4 and longitudinal frequencies at most 52. -/
theorem packet_envelope {ε h k : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1 / 2 ^ 41)
    (hh : h ≤ 663224983) (hk : k ≤ 152920470055880297903) :
    ε * h + ε ^ 2 * k < 0.00034 := by
  have h1 := mul_le_mul_of_nonneg_left hh he
  have h2 := mul_le_mul_of_nonneg_left hk (sq_nonneg ε)
  have h3 := pow_le_pow_left₀ he he' 2
  linarith only [h1, h2, h3, he']

/-- The two explicit constants used to put an exterior ball on the wall. -/
theorem packet_hessian :
    (0.001 : ℝ) + 0.00034 * ((4 * 2.1 + 52 * 1.01) ^ 2 + 4 * 4.3 + 52 * 0.01) < 1.3 := by norm_num

/-- Squared 15-to-10 keV partition envelope (electron rest-energy worst case),
the initial SI field scale and the upper bound on the voltage in the slab. -/
theorem nominal_inputs :
    (15 / 10 : ℝ) ^ 3 * (1 + 15 / 8 * (15 / 510) + 15 / 16 * (15 / 510) ^ 2) ^ 2 < 1.95 ^ 2 ∧
    (11 * 1e-8 * 1.95 * 1.60218e-19 * 1e20 / 8.85e-12 : ℝ) < 390000 ∧
    (1.95 * 1.60218e-19 * 1e20 * (1.25e-8) ^ 2 / (2 * 8.85e-12 * 0.981) : ℝ) < 0.0003 := by
  norm_num

/-- Supporting-sphere criterion for squared distances on a short chord. -/
theorem exterior_ball {chordSq normalDisplacement normalLength : ℝ}
    (hL : 1 ≤ normalLength) (hs : 0 ≤ chordSq)
    (htaylor : normalLength * normalDisplacement ≤ 1.3 * chordSq / 2) :
    normalDisplacement ≤ chordSq := by
  by_cases hn : 0 ≤ normalDisplacement
  · nlinarith only [htaylor, hs, mul_nonneg (sub_nonneg.mpr hL) hn]
  · linarith only [hs, hn]

/-- At most 350 km major radius and at least 2^45 repeats give a physical
reference minor scale below 10 nm even on the largest admitted member. -/
theorem protected_size {R N ℓ : ℝ} (hN : (2 : ℝ) ^ 45 ≤ N) (hℓ : 0 ≤ ℓ)
    (hR : R ≤ 350000) (hgeo : R = N * ℓ) : ℓ < 1e-8 := by
  nlinarith only [hR, hgeo, mul_nonneg (sub_nonneg.mpr hN) hℓ]

end PlasmaLean.Design.CompactElectrostaticSheath
