/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.AxisymmetricCoreMatching
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

/-!
# Closed magnetic traces of prescribed strength on a torus of revolution

Write β = u ds + v dφ in meridian arclength and azimuth. The exterior
vacuum form is closed, with u² + v²/R² = h(s). The constants P and L are
its two marked periods per coordinate period. The core conclusions below
are the two smooth graph rigidity tests and their current-sheet consequence.
-/

public section
noncomputable section
namespace PlasmaLean.Design.AxisymmetricSheetTrace

open MeasureTheory Set

/-- Clairaut momentum is conserved along the field-dual of the closed
surface form. Inputs are closedness and the azimuthal derivative of the
prescribed squared norm; invR₂ is the inverse squared cylindrical radius. -/
theorem axial_first_integral {u v invR₂ uφ vs vφ : ℝ}
    (closed : vs = uφ) (eikonal : 2 * u * uφ + 2 * invR₂ * v * vφ = 0) :
    u * vs + invR₂ * v * vφ = 0 := by
  rw [closed]
  linarith only [eikonal]

/-- At an extremum of the difference of same-period primitives the two
forms agree. The eikonal then fixes the signed meridional coefficient. -/
theorem extremum_selects_sign {t b z h : ℝ} (hb : 0 < b)
    (reference : b ^ 2 + z = h) (extremum : (t * b) ^ 2 + z = h) :
    t = -1 ∨ t = 1 := by
  have product : (t + 1) * (t - 1) * b ^ 2 = 0 := by nlinarith only [reference, extremum]
  obtain e | e := mul_eq_zero.mp ((mul_eq_zero.mp product).resolve_right (pow_ne_zero _ hb.ne'))
  · exact Or.inl (by linarith only [e])
  · exact Or.inr (by linarith only [e])

/-- A periodic primitive gives vanishing mean derivative in one angle.
Applying this in each angular coordinate verifies the invariant density
used in the subcritical calibration. -/
theorem periodic_derivative_integral {f df : ℝ → ℝ} {T : ℝ}
    (period : f T = f 0) (differentiable : ∀ x ∈ uIcc 0 T, HasDerivAt f (df x) x)
    (integrable : IntervalIntegrable df volume 0 T) : (∫ x in 0..T, df x) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt differentiable integrable, period, sub_self]

/-- Integrating the difference of the two squared eikonals against an
invariant density forces both components of the exact perturbation to
vanish. In the application d and e are meridional and azimuthal derivatives
of the single-valued periodic difference potential. -/
theorem calibrated_graph {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {d e k drift : X → ℝ} (metric : ∀ᵐ x ∂ν, 0 < k x)
    (identity : ∀ᵐ x ∂ν, d x ^ 2 + k x * e x ^ 2 = -2 * drift x)
    (i : Integrable drift ν) (invariant : (∫ x, drift x ∂ν) = 0) :
    ∀ᵐ x ∂ν, d x = 0 ∧ e x = 0 := by
  let w := fun x => d x ^ 2 + k x * e x ^ 2
  have hi : Integrable w ν := (i.const_mul (-2)).congr (identity.mono fun _ h => h.symm)
  have hw : 0 ≤ᵐ[ν] w := by
    filter_upwards [metric] with x hx
    exact add_nonneg (sq_nonneg _) (mul_nonneg hx.le (sq_nonneg _))
  have hz : (∫ x, w x ∂ν) = 0 := by
    rw [integral_congr_ae identity, integral_const_mul, invariant, mul_zero]
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hw hi).mp hz, metric] with x hx hk
  change d x ^ 2 + k x * e x ^ 2 = 0 at hx
  have ez : k x * e x ^ 2 = 0 := by
    nlinarith only [hx, sq_nonneg (d x), mul_nonneg hk.le (sq_nonneg (e x))]
  have dz : d x ^ 2 = 0 := by linarith only [hx, ez]
  exact ⟨by simpa using dz, by simpa using (mul_eq_zero.mp ez).resolve_left hk.ne'⟩

/-- Once |λ| exceeds the absolute mean axial circulation, the part of a
potential with the axial period removed increases uniformly along a trapped
meridional lift. This is the dimensionful lower numerator. -/
theorem positive_drift {mom L : ℝ} (above : |L| < |mom|) : 0 < mom * (mom - L) := by
  rcases le_total 0 mom with h | h
  · rw [abs_of_nonneg h] at above
    exact mul_pos ((abs_nonneg L).trans_lt above) (sub_pos.mpr ((le_abs_self _).trans_lt above))
  · rw [abs_of_nonpos h] at above
    apply mul_pos_of_neg_of_neg
    · linarith only [abs_nonneg L, above]
    · linarith only [neg_le_abs L, above]

/-- A bounded primitive on a forward-complete lifted orbit cannot grow
with a fixed positive lower speed. The proof uses its genuine derivative
at a mean-value point on a sufficiently long finite interval. -/
theorem bounded_orbit_excludes_drift (F dF : ℝ → ℝ) {M speed : ℝ} (hs : 0 < speed)
    (bound : ∀ t ≥ 0, F t ≤ M) (der : ∀ t ≥ 0, HasDerivAt F (dF t) t)
    (drift : ∀ t > 0, speed ≤ dF t) : False := by
  let T := (M - F 0 + 1) / speed
  have b0 := bound 0 le_rfl
  have hT : 0 < T := div_pos (by linarith only [b0]) hs
  obtain ⟨t, ht, slope⟩ := exists_hasDerivAt_eq_slope F dF hT
    (fun x hx => (der x hx.1).continuousAt.continuousWithinAt) (fun x hx => der x hx.1.le)
  rw [sub_zero] at slope
  have inc := (le_div_iff₀ hT).mp ((drift t ht.1).trans_eq slope)
  have step : speed * T = M - F 0 + 1 := by dsimp [T]; field_simp
  linarith only [inc, step, bound T hT.le]

/-- The actual reduced potential has derivative u² + λ(λ−L)/R².
If |λ| exceeds the neck capacity its meridional lift stays bounded.
Together these two independent inputs rule out that excess. -/
theorem orbit_capacity {a L mom k M : ℝ} (F u invR₂ : ℝ → ℝ)
    (periodCap : |L| ≤ a) (metric : 0 < k) (radius : ∀ t > 0, k ≤ invR₂ t)
    (trapped : a < |mom| → ∀ t ≥ 0, F t ≤ M)
    (der : ∀ t ≥ 0, HasDerivAt F (u t ^ 2 + mom * (mom - L) * invR₂ t) t) :
    |mom| ≤ a := by
  by_contra! above
  have coeff := positive_drift (periodCap.trans_lt above)
  apply bounded_orbit_excludes_drift F _ (mul_pos coeff metric) (trapped above) der
  intro t ht
  linarith only [sq_nonneg (u t), mul_le_mul_of_nonneg_left (radius t ht) coeff.le]

/-- The orbit cap at a critical positive or negative period forces
longitude momentum to be exactly its mean almost everywhere. With full
support and continuity this applies pointwise to each latitude. -/
theorem critical_longitude {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] {v : X → ℝ} {a L : ℝ} (iv : Integrable v ν)
    (cap : ∀ᵐ x ∂ν, |v x| ≤ a) (mean : (∫ x, v x ∂ν) = L) (critical : |L| = a) :
    ∀ᵐ x ∂ν, v x = L := by
  by_cases sign : 0 ≤ L
  · rw [abs_of_nonneg sign] at critical
    have nonneg : ∀ᵐ x ∂ν, 0 ≤ L - v x :=
      cap.mono fun x hx => sub_nonneg.mpr ((le_abs_self _).trans (hx.trans_eq critical.symm))
    have hi := (integrable_const (μ := ν) L).sub iv
    have zero : (∫ x, L - v x ∂ν) = 0 := by
      rw [integral_sub (integrable_const _) iv, mean, integral_const]
      simp
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae nonneg hi).mp zero] with x hx
    exact (sub_eq_zero.mp hx).symm
  · rw [abs_of_neg (lt_of_not_ge sign)] at critical
    have nonneg : ∀ᵐ x ∂ν, 0 ≤ v x - L := cap.mono fun x hx => by
      have h := (neg_le_abs (v x)).trans hx
      linarith only [h, critical]
    have hi := iv.sub (integrable_const (μ := ν) L)
    have zero : (∫ x, v x - L ∂ν) = 0 := by
      rw [integral_sub iv (integrable_const _), mean, integral_const]
      simp
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae nonneg hi).mp zero] with x hx
    exact sub_eq_zero.mp hx

/-- Replacing r/(1+κr cos θ) by r on a radial segment costs at most 18κ
in the integrand throughout the actual bore, where 0 ≤ r ≤ 3. -/
theorem bent_integrand_error {r κ x : ℝ} (hr : 0 ≤ r) (bore : r ≤ 3)
    (bend : 0 ≤ κ) (cosine : |x| ≤ 1) (den : 1 / 2 ≤ 1 + κ * r * x) :
    |r / (1 + κ * r * x) - r| ≤ 18 * κ := by
  have hpos : 0 < 1 + κ * r * x := by linarith only [den]
  have id : r / (1 + κ * r * x) - r = -(κ * r ^ 2 * x) / (1 + κ * r * x) := by
    apply (eq_div_iff hpos.ne').mpr
    rw [sub_mul, div_mul_cancel₀ _ hpos.ne']
    ring
  rw [id, abs_div, abs_neg, abs_mul, abs_mul, abs_of_nonneg bend, abs_of_nonneg (sq_nonneg r),
    abs_of_pos hpos, div_le_iff₀ hpos]
  have r₂ : r ^ 2 ≤ 9 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr bore) (by linarith : 0 ≤ 3 + r)]
  have h := mul_le_mul_of_nonneg_left r₂ bend
  have j := mul_le_mul_of_nonneg_left cosine (mul_nonneg bend (sq_nonneg r))
  nlinarith only [h, j, mul_le_mul_of_nonneg_left den (show 0 ≤ 18 * κ by positivity)]

/-- The new full-range weighted-cut test. The tabulated A, B, D are the
cosine-two coefficients of k+h²/2, hk and k²/2 in the angular average.
The real normalized Fourier coefficient of the bend error is E. -/
theorem packet_cosine_two {ε A B D E : ℝ} (he : 0 < ε) (size : ε ≤ 1e-10)
    (constant : A ≤ -9e17) (linear : B ≤ 3e27) (quadratic : D ≤ 0)
    (bend : |E| ≤ 72 * 2 ^ 37 * ε ^ 2) :
    ε ^ 2 * (A + ε * B + ε ^ 2 * D) + E < -(5e17 * ε ^ 2) := by
  have hb := mul_le_mul_of_nonneg_left linear he.le
  have hc := mul_le_mul_of_nonneg_right size (by norm_num : (0 : ℝ) ≤ 3e27)
  have hd := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ε) quadratic
  have norm : A + ε * B + ε ^ 2 * D ≤ -6e17 := by linarith only [constant, hb, hc, hd]
  have all := mul_le_mul_of_nonneg_left norm (sq_nonneg ε)
  have err := (le_abs_self E).trans bend
  norm_num at err
  nlinarith only [all, err, sq_pos_of_pos he]

/-- At the fixed crossing θ=π/2, s=π the wall moves strictly with s on
the full admissible amplitude range. The two Fourier interval inputs are
the actual h_s and k_s sampled at this point. -/
theorem packet_moving_cut {ε D₁ D₂ : ℝ} (he : 0 < ε) (size : ε ≤ 1e-10)
    (first : 13481109 ≤ D₁) (second : -510718094629701 ≤ D₂) :
    0 < ε * D₁ + ε ^ 2 * D₂ := by
  have lo := mul_le_mul_of_nonneg_left second he.le
  have corr := mul_le_mul_of_nonneg_right size (by norm_num : (0 : ℝ) ≤ 510718094629701)
  have h : 0 < D₁ + ε * D₂ := by linarith only [first, lo, corr]
  nlinarith only [mul_pos he h]

/-- A vacuum gap with zero magnetic field cannot support a positive jump
from the inner gas pressure to the outside pressure. -/
theorem zero_gap_excludes_drop {μ pIn pOut inner₂ outer₂ : ℝ} (hμ : 0 < μ)
    (inner : 0 ≤ inner₂) (zero : outer₂ = 0)
    (jump : outer₂ = inner₂ + 2 * μ * (pIn - pOut)) : pIn ≤ pOut := by
  by_contra! high
  nlinarith only [zero, jump, inner, mul_pos hμ (sub_pos.mpr high)]

/-- If meridional traces vanish after the crossing argument, a constant
toroidal field coefficient must also vanish by the negative weighted-cut
test, contradicting force balance for a positive inside pressure drop. -/
theorem packet_excludes_drop {ε A B D E C μ pIn pOut inner₂ outer₂ : ℝ}
    (he : 0 < ε) (size : ε ≤ 1e-10) (constant : A ≤ -9e17)
    (linear : B ≤ 3e27) (quadratic : D ≤ 0) (bend : |E| ≤ 72 * 2 ^ 37 * ε ^ 2)
    (cut : C * (ε ^ 2 * (A + ε * B + ε ^ 2 * D) + E) = 0)
    (meridional : C = 0 → outer₂ = 0) (hμ : 0 < μ) (inner : 0 ≤ inner₂)
    (jump : outer₂ = inner₂ + 2 * μ * (pIn - pOut)) : pIn ≤ pOut := by
  have coeff := packet_cosine_two he size constant linear quadratic bend
  have neg : ε ^ 2 * (A + ε * B + ε ^ 2 * D) + E < 0 :=
    coeff.trans (neg_neg_of_pos (by positivity))
  have hc := (mul_eq_zero.mp cut).resolve_right neg.ne
  exact zero_gap_excludes_drop hμ inner (meridional hc) jump

end PlasmaLean.Design.AxisymmetricSheetTrace
