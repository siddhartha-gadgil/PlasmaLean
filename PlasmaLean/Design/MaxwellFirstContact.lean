/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.ShapedWallCoilScale
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! # Full-particle first contact from a Maxwell field-energy budget

The reference guide is the harmonic field at the actual cut flux. A stopped
test cohort retains its phase-space density bound under Lorentz transport.
This controls the mean squared perturbing force even when its pointwise peak
is large. Momentum is in initial thermal units and flight time is normalized
to one. The physical characteristic and bounded-domain Hodge reductions are
stated in the accompanying research note. -/

public section
noncomputable section

namespace PlasmaLean.Design.MaxwellFirstContact

open MeasureTheory Set

/-- The Lorentz force of both perturbed fields can be charged to their joint
energy. Here a and b are their magnitudes in the same electric field units
and u is the speed in light-speed units. -/
theorem field_pair (a b u : ℝ) :
    (a + u * b) ^ 2 ≤ (1 + u ^ 2) * (a ^ 2 + b ^ 2) := by
  nlinarith only [sq_nonneg (b - u * a)]

/-- A density cap on the active cohort transfers volume field-energy
estimates to the particles still in flight. Density may vanish on any set. -/
theorem active_occupation {X : Type*} [MeasurableSpace X] (vol : Measure X)
    (n force energy : X → ℝ) {A k : ℝ} (hA : 0 ≤ A)
    (hf : Integrable (fun x => n x * force x) vol) (he : Integrable energy vol)
    (hn : ∀ᵐ x ∂vol, n x ∈ Icc (0 : ℝ) A)
    (hF : ∀ᵐ x ∂vol, 0 ≤ force x ∧ force x ≤ k * energy x) :
    (∫ x, n x * force x ∂vol) ≤ (A * k) * ∫ x, energy x ∂vol := by
  rw [← integral_const_mul]
  apply integral_mono_ae hf (he.const_mul _)
  filter_upwards [hn, hF] with x hnx hx
  calc
    n x * force x ≤ A * force x := mul_le_mul_of_nonneg_right hnx.2 hx.1
    _ ≤ A * (k * energy x) := mul_le_mul_of_nonneg_left hx.2 hA
    _ = _ := by ring

/-- A squared force integral pays for an impulse with any weight: constant
for momentum, triangular for displacement. With squared triangular norm
1/3 this yields the factor of three in the miss estimate. -/
theorem impulse_square {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (weight force : X → ℝ)
    (iw : Integrable (fun x => weight x ^ 2) ν)
    (iforce : Integrable (fun x => force x ^ 2) ν)
    (iwf : Integrable (fun x => weight x * force x) ν)
    {a : ℝ} (ha : 0 < a) (mass : (∫ x, weight x ^ 2 ∂ν) = a) :
    (∫ x, weight x * force x ∂ν) ^ 2 ≤ a * ∫ x, force x ^ 2 ∂ν := by
  let I := ∫ x, weight x * force x ∂ν
  let k := I / a
  have eq : k * a = I := div_mul_cancel₀ I ha.ne'
  have h := integral_mono_ae ((iwf.const_mul (2 * k)).sub (iw.const_mul (k ^ 2)))
    iforce (by
      filter_upwards with x
      dsimp only [Pi.sub_apply]
      nlinarith only [sq_nonneg (force x - k * weight x)])
  simp only [Pi.sub_apply, integral_sub (iwf.const_mul _) (iw.const_mul _),
    integral_const_mul, mass] at h
  change 2 * k * I - k ^ 2 * a ≤ _ at h
  change I ^ 2 ≤ _
  calc
    I ^ 2 = a * (2 * k * I - k ^ 2 * a) := by rw [← eq]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h ha.le

/-- Charge the measure of misses inside the chosen launch set to the mean
nonnegative impulse cost. All particles outside that set may be lost to the
estimate. Contact and interrupted paths are handled by their actual counts. -/
theorem costly_misses {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsFiniteMeasure ν] (miss : Set X) (cost : X → ℝ) {threshold : ℝ}
    (hm : MeasurableSet miss) (hc : Integrable cost ν) (hpos : ∀ᵐ x ∂ν, 0 ≤ cost x)
    (price : ∀ᵐ x ∂ν, x ∈ miss → threshold ≤ cost x) :
    threshold * ν.real miss ≤ ∫ x, cost x ∂ν := by
  have h := integral_mono_ae
    ((integrable_const threshold).indicator hm) hc (by
      filter_upwards [hpos, price] with x hp hx
      by_cases h : x ∈ miss
      · simpa [indicator_of_mem h] using hx h
      · simpa [indicator_of_notMem h] using hp)
  rw [integral_indicator hm, setIntegral_const, smul_eq_mul, mul_comm] at h
  exact h

/-- A first passage through the stopped momentum shell needs finite
perturbing impulse after subtracting the harmonic guide impulse. -/
theorem shell_stop {guide impulse cost : ℝ} (h : 0.5 ≤ guide + impulse)
    (hg : guide ≤ 0.025) (hi : impulse ^ 2 ≤ cost) : 0.225 ≤ cost := by
  have lo : 0.475 ≤ impulse := by linarith
  have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.475) lo 2
  linarith only [hs, hi]

/-- The transverse displacement needed on an uninterrupted surviving orbit.
The fixed guide accounts for at most half its full time impulse. -/
theorem miss_price {s width guide shift cost : ℝ} (survives : s ≤ width + guide / 2 + shift)
    (hw : width ≤ 0.144) (mom : 3 * shift ^ 2 ≤ cost) :
    (0.399 ≤ s → guide ≤ 0.001 → 0.185 ≤ cost) ∧
      (0.327 ≤ s → guide ≤ 0.025 → 0.085 ≤ cost) := by
  constructor
  · intro hv hg
    have lo : 0.2545 ≤ shift := by linarith
    nlinarith only [mom, pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.2545) lo 2]
  · intro hv hg
    have lo : 0.1705 ≤ shift := by linarith
    nlinarith only [mom, pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.1705) lo 2]

/-- Elementary comparison of the Jüttner normalization with a Gaussian.
The kinetic-energy Jacobian's remaining square root is bounded by its
tangent. The comparison works on the entire uncut initial spectrum. -/
theorem thermal_jacobian {u r : ℝ} (hu : 0 ≤ u) (mass : r ^ 2 = 1 + u / 2) :
    (1 + u) * r ≤ 1 + 5 / 4 * u + u ^ 2 / 4 := by
  have hs : r ≤ 1 + u / 4 := by
    by_contra! larger
    have h := mul_self_lt_mul_self (by linarith : 0 ≤ 1 + u / 4) larger
    nlinarith only [mass, h, sq_nonneg u]
  nlinarith only [mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ 1 + u)]

/-- SI coefficients per keV of available electric and nonharmonic magnetic
energy per initially loaded D–T pair. -/
theorem force_budget {a L occ energy : ℝ} (hL : 0 ≤ L)
    (hLmax : L ≤ 3e-7) (hocc : occ ≤ 24.3) (henergy : 0 ≤ energy)
    (h : a ≤ (L / 15000) ^ 2 * occ *
      (2 * 5e19 * 1.602176634e-16 / 8.85e-12) * energy) :
    a ≤ 0.00001761 * energy := by
  have len := pow_le_pow_left₀ (by positivity : 0 ≤ L / 15000)
    (show L / 15000 ≤ 3e-7 / 15000 by linarith only [hLmax]) 2
  have prod := (mul_le_mul_of_nonneg_left hocc (sq_nonneg (L / 15000))).trans
    (mul_le_mul_of_nonneg_right len (by norm_num : (0 : ℝ) ≤ 24.3))
  have constBound := mul_le_mul_of_nonneg_right prod
    (by norm_num : (0 : ℝ) ≤ 2 * 5e19 * 1.602176634e-16 / 8.85e-12)
  have base : (L / 15000) ^ 2 * occ * (2 * 5e19 * 1.602176634e-16 / 8.85e-12) ≤
      0.00001761 := by linarith only [constBound]
  exact h.trans (mul_le_mul_of_nonneg_right base henergy)

/-- When the magnetic field is decomposed at fixed flux, its harmonic
energy cancels from the first law. This accounts for possible supplied
energy, kinetic stock and a signed cross term explicitly. -/
theorem available_energy {magnetic guide cross perturb electric kinetic initial supplied : ℝ}
    (decompose : magnetic = guide + 2 * cross + perturb) (sameFlux : cross = 0)
    (balance : magnetic + electric + kinetic ≤ guide + initial + supplied)
    (hkin : 0 ≤ kinetic) : electric + perturb ≤ initial + supplied := by
  linarith only [decompose, sameFlux, balance, hkin]

/-- Pass from the test cohort, impulse cost and interrupted trajectories
to the quantitative inequality on actual contacts. All counts use the
initial tagged population as denominator. -/
theorem contact_account {Z cohort miss hit interrupted price cost : ℝ} (hz : 0 < Z)
    (hp : 0 ≤ price) (births : 0.918 ≤ Z * cohort)
    (partition : cohort ≤ miss + hit + interrupted) (budget : price * miss ≤ cost) :
    price * (0.918 / Z - (hit + interrupted)) ≤ cost := by
  have h := (div_le_iff₀ hz).mpr (by linarith only [births] : 0.918 ≤ cohort * Z)
  have h' : 0.918 / Z - (hit + interrupted) ≤ miss := by linarith
  exact (mul_le_mul_of_nonneg_left h' hp).trans budget

/-- Quantitative thermal first contacts at 15 keV. The input shortfall is
the linked measure of actual contacts plus interrupted tags. -/
theorem thermal_contacts {energy ion electron : ℝ} (he : energy ≤ 100)
    (hi : 0.185 * (0.918 / 1.0001 - ion) ≤ 1.001 * 0.00001761 * energy)
    (hel : 0.085 * (0.918 / 1.06 - electron) ≤ 1.61 * 0.00001761 * energy) :
    0.90 < ion ∧ 0.83 < electron := by constructor <;> linarith only [hi, hel, he]

/-- Engineering an electromagnetic response to avoid half the contacts
would require a large energy above the harmonic guide; this is inventory,
not an assumption that all that energy is drawn every cycle. -/
theorem minimum_perturbation {energy ion electron : ℝ}
    (hi : 0.185 * (0.918 / 1.0001 - ion) ≤ 1.001 * 0.00001761 * energy)
    (hel : 0.085 * (0.918 / 1.06 - electron) ≤ 1.61 * 0.00001761 * energy) :
    (ion ≤ 0.5 → 4300 < energy) ∧ (electron ≤ 0.5 → 1000 < energy) := by
  constructor <;> intro avoided <;> linarith only [hi, hel, avoided]

end PlasmaLean.Design.MaxwellFirstContact
