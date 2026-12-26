/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Kinetic.SheathWallStress
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! # Time-integrated material loads on a compact toroidal vessel

The transverse finite-pulse stress test controls an impulse moment. Integrating
the relativistic momentum price against a passive wall and applying finite
rest-mass and energy inventories bounds the corresponding material support.
No pointwise electric-field or low-momentum distribution cap enters. -/

public section
noncomputable section

namespace PlasmaLean.Design.CompactWallLoad

open MeasureTheory

/-- Interior magnetic and electric bending errors cost their energies.
The kinetic longitudinal stress may be as large as twice kinetic energy.
Magnetic field entries here are squared teslas; electric entries are
permittivity times squared field in pascals. -/
theorem bulk_energy_floor {μ δ ψ h t B Bφ E Eφ K : ℝ} (hμ : 0 < μ) (hψ : |ψ| ≤ δ)
    (ht : 0 ≤ t) (tkin : t ≤ 2 * K) (hB : 0 ≤ Bφ) (hBφ : Bφ ≤ B)
    (hE : 0 ≤ Eφ) (hEφ : Eφ ≤ E) :
    Bφ / μ + h - 2 * δ * (K + E / 2 + B / (2 * μ)) ≤
      h + ψ * t + Eφ + ψ * (E / 2 - Eφ) + (Bφ + ψ * (B / 2 - Bφ)) / μ := by
  have hd := (abs_nonneg _).trans hψ
  have hb := Kinetic.SheathWallStress.transverse_field hψ hB hBφ
  have he := Kinetic.SheathWallStress.transverse_field hψ hE hEφ
  have hp := mul_le_mul_of_nonneg_right (abs_le.mp hψ).1 ht
  have hkin := mul_le_mul_of_nonneg_left tkin hd
  have hmag := div_le_div_of_nonneg_right hb hμ.le
  have hBall : 0 ≤ B := hB.trans hBφ
  have hi : 0 ≤ δ * B / (2 * μ) := by positivity
  have hel : 0 ≤ δ * E / 2 := by nlinarith only [mul_nonneg hd (hE.trans hEφ)]
  simp only [div_eq_mul_inv, mul_inv_rev] at hmag hi ⊢
  linarith only [hmag, he, hp, hkin, hi, hel, hE]

/-- Integrate a one-way momentum price directly on wall spacetime with
measure dA dt/V. The input work is X·Πn, and |X|≤a. The passive
return condition is included in the local two-sided price. -/
theorem wall_impulse {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (work mass energy : Y → ℝ) {a w invC : ℝ}
    (iw : Integrable work ν) (im : Integrable mass ν) (ie : Integrable energy ν)
    (price : ∀ᵐ y ∂ν, work y ≤ a * (w * mass y + 2 * (1 / w + invC) * energy y)) :
    (∫ y, work y ∂ν) ≤ a * (w * (∫ y, mass y ∂ν) +
      2 * (1 / w + invC) * ∫ y, energy y ∂ν) := by
  have it : Integrable (fun y => w * mass y + 2 * (1 / w + invC) * energy y) ν :=
    (im.const_mul _).add (ie.const_mul _)
  have h := integral_mono_ae iw (it.const_mul a) price
  rwa [integral_const_mul, integral_add (im.const_mul _) (ie.const_mul _),
    integral_const_mul, integral_const_mul] at h

/-- After integrating the two unsigned directional prices separately,
whole-history passivity suffices. Local returns may exceed local incidence. -/
theorem aggregate_return {a w k J Jr E Er work : ℝ} (ha : 0 ≤ a) (hw : 0 < w) (hk : 0 ≤ k)
    (hm : Jr ≤ J) (he : Er ≤ E)
    (unsigned : work ≤ a * (w / 2 * (J + Jr) + (1 / w + k) * (E + Er))) :
    work ≤ a * (w * J + 2 * (1 / w + k) * E) := by
  apply unsigned.trans
  apply mul_le_mul_of_nonneg_left _ ha
  exact Kinetic.SheathWallStress.passive_wall hw hk hm he le_rfl

/-- Integrate the time derivative of the tested momentum. The profiles
are spatial moments per volume; the difference of endpoint values is
signed and no pointwise bound on their derivatives is needed. -/
theorem momentum_over_interval {s T : ℝ} (moment bulk boundary force : ℝ → ℝ)
    (ib : IntervalIntegrable bulk volume s T) (iw : IntervalIntegrable boundary volume s T)
    (iforce : IntervalIntegrable force volume s T)
    (weak : ∀ t ∈ Set.uIcc s T, HasDerivAt moment (bulk t - boundary t + force t) t) :
    (∫ t in s..T, bulk t) = (∫ t in s..T, boundary t) + (moment T - moment s) -
      ∫ t in s..T, force t := by
  have idiff : IntervalIntegrable (fun t => bulk t - boundary t) volume s T := ib.sub iw
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt weak (idiff.add iforce)
  rw [intervalIntegral.integral_add idiff iforce, intervalIntegral.integral_sub ib iw] at h
  linarith

/-- Spacetime weak balance with signed source and endpoint storage.
The bulk/boundary moments are time-integrated per physical volume.
Only the boundary Maxwell term uses a boundary field allowance. -/
theorem necessary_impulse {τ hot bend flux magnetic source floor boundary
    bulk storage force material : ℝ} (weak : bulk = boundary + storage - force)
    (inside : τ * (hot - bend + flux) ≤ bulk)
    (outside : boundary ≤ τ * magnetic + material)
    (sourceBound : τ * source ≤ force) (ht : 0 ≤ τ)
    (needed : floor ≤ hot + source - bend + (flux - magnetic)) :
    τ * floor ≤ material + storage := by
  linarith only [weak, inside, outside, sourceBound, mul_le_mul_of_nonneg_left needed ht]

/-- The retained whole-vessel magnetic flux and measured magnetic boundary
stress leave more than 25.7 kPa for matter and endpoint storage.
There is no interior magnetic peak or pointwise electric-field hypothesis. -/
theorem compact_demand {μ δ hot bend source F2 B2 : ℝ}
    (hμ : 0.00000125 ≤ μ) (hδ : δ ≤ 0.000000003) (bpos : 0 ≤ B2)
    (field : (4.999 : ℝ) ^ 2 ≤ F2) (wall : B2 ≤ (5.05 : ℝ) ^ 2)
    (thermal : 436800 ≤ hot) (curvature : bend ≤ 1.2) (forcing : -1000 ≤ source) :
    25700 ≤ hot + source - bend + (F2 / μ - (1 + δ / 2) * B2 / μ) := by
  have upper : (1 + δ / 2) * B2 ≤ (1 + 0.000000003 / 2) * (5.05 : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_right (by linarith : 1 + δ / 2 ≤ 1 + 0.000000003 / 2)
      bpos).trans (mul_le_mul_of_nonneg_left wall (by norm_num))
  have h : (1 + δ / 2) * B2 - F2 ≤ 410050 * μ := by linarith
  have hi := (div_le_iff₀ (by linarith : 0 < μ)).mpr h
  rw [sub_div] at hi
  linarith

/-- Trial speed 20 Mm/s controls both total field and particle momentum
at an endpoint from combined nonrest energy and rest mass per volume. -/
theorem endpoint_price {ρ kinetic em g : ℝ} (mass : ρ ≤ 0.000001)
    (eem : 0 ≤ em) (energy : kinetic + em ≤ 200000000)
    (price : g ≤ 10000000 * ρ + kinetic / 20000000 + (kinetic + em) / 299000000) :
    g < 21 := by linarith

/-- The same trial speed prices cumulative incident rest mass and energy
when a common positive fraction is retained in each ledger. -/
theorem finite_stock_price {α mass energy impulse : ℝ} (hα : 0 ≤ α)
    (hm : α * mass ≤ 0.000001) (he : α * energy ≤ 200000000)
    (price : impulse ≤ 20000000 * mass + 2 * (1 / 20000000 + 1 / 299000000) * energy) :
    α * impulse < 41.35 := by
  linarith only [hm, he, mul_le_mul_of_nonneg_left price hα]

/-- A one-percent retained fraction in both finite inventories forces a
pulse shorter than 35 microseconds under the compact demand and endpoints. -/
theorem compact_lifetime {τ a impulse : ℝ} (ha : 0 ≤ a) (width : a ≤ 0.000213)
    (stock : 0.01 * impulse ≤ 41.35) (balance : τ * 25700 ≤ a * (impulse + 42)) :
    τ < 0.000035 := by
  have h : impulse + 42 ≤ 4177 := by linarith
  have h' := (mul_le_mul_of_nonneg_left h ha).trans
    (mul_le_mul_of_nonneg_right width (by norm_num : (0 : ℝ) ≤ 4177))
  linarith only [balance, h']

/-- At geometrically similar compact scales, the allowable duration
decreases linearly with the major radius in metres. -/
theorem scaled_lifetime {τ a R impulse : ℝ} (ha : 0 ≤ a) (hR : 0 < R)
    (width : a ≤ 0.00000000213 * R) (stock : 0.01 * impulse ≤ 41.35)
    (balance : τ * 25700 ≤ a * (impulse + 42)) : τ < 0.00000000035 * R := by
  have h : impulse + 42 ≤ 4177 := by linarith
  have h' := (mul_le_mul_of_nonneg_left h ha).trans
    (mul_le_mul_of_nonneg_right width (by norm_num : (0 : ℝ) ≤ 4177))
  linarith only [balance, h', hR]

/-- For a 10 ms thermal interval, at least one of the two net retention
fractions must fall below 3.5×10⁻⁵. α is any common lower bound. -/
theorem ten_millisecond_retention {τ a impulse α : ℝ} (ht : 0.01 ≤ τ) (ha : 0 ≤ a)
    (width : a ≤ 0.000213) (hα : 0 ≤ α) (stock : α * impulse ≤ 41.35)
    (balance : τ * 25700 ≤ a * (impulse + 42)) : α < 0.000035 := by
  have hb : 0.01 * 25700 ≤ a * (impulse + 42) := by linarith
  have scaled := mul_le_mul_of_nonneg_left hb hα
  have stockBound : a * (α * impulse) ≤ 0.000213 * 41.35 :=
    (mul_le_mul_of_nonneg_left stock ha).trans
      (mul_le_mul_of_nonneg_right width (by norm_num))
  have geom := mul_le_mul_of_nonneg_right width hα
  nlinarith only [scaled, stockBound, geom]

/-- With only a mass-retention budget, the corresponding 10 ms history
forces a large incident power, even if the returning particles carry
back all of their kinetic energy. The area factor is a·area/V≤3. -/
theorem incident_power_floor {τ a mass q : ℝ} (ht : 0.01 ≤ τ) (ha : 0 ≤ a)
    (width : a ≤ 0.000213) (massBudget : 0.01 * mass ≤ 0.000001)
    (balance : τ * 25700 ≤ a * (299000000 * mass + 42) +
      (4 / 299000000) * 3 * q * τ) : 600000000000 < q := by
  have hm : 299000000 * mass + 42 ≤ 29942 := by linarith
  have ah := (mul_le_mul_of_nonneg_left hm ha).trans
    (mul_le_mul_of_nonneg_right width (by norm_num : (0 : ℝ) ≤ 29942))
  by_contra! low
  have ht' : 0 ≤ τ := by linarith
  have hq := mul_le_mul_of_nonneg_right low ht'
  nlinarith only [balance, ht, ah, hq]

end PlasmaLean.Design.CompactWallLoad
