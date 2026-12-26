/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.KineticWallImpulse
public import PlasmaLean.Design.HarmonicPulseWallExclusion
import all PlasmaLean.Design.FermionWallPressure

/-!
# Tangentially drifting thermal populations at a material wall

N-358 relates angularly isotropic proper-frame distributions to the actual
one-way gross kinetic flux. A single electronic rest frame bounds the sum
of the proper ion charge densities even if the ion drifts differ.
-/

public section
noncomputable section
namespace PlasmaLean.Design.DriftingThermalWall
open MeasureTheory FermionWallPressure
open scoped RealInnerProductSpace

/-- Future unit timelike vectors have Lorentz scalar product at least one
in the positive-time convention. Spatial four-velocities need not be parallel. -/
theorem relative_gamma {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ua : a ^ 2 = 1 + ‖u‖ ^ 2) (vb : b ^ 2 = 1 + ‖v‖ ^ 2) :
    1 ≤ a * b - ⟪u, v⟫ := by
  have squares : (1 + ‖u‖ * ‖v‖) ^ 2 ≤ (a * b) ^ 2 := by
    rw [mul_pow, ua, vb]
    nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  have cauchy := (le_abs_self ⟪u, v⟫).trans (abs_real_inner_le_norm u v)
  have compare : 1 + ‖u‖ * ‖v‖ ≤ a * b := by
    exact (sq_le_sq₀ (by positivity) (mul_nonneg ha hb)).mp squares
  linarith

/-- Contract the number four-current identity with the electron four-velocity.
The second hypothesis is its spatial component dotted with that velocity. -/
theorem proper_charge {I : Type*} (ions : Finset I)
    (charge γ projection : I → ℝ) {n a : ℝ}
    (time : n * a = ∑ i ∈ ions, charge i * γ i)
    (space : n * (a ^ 2 - 1) = ∑ i ∈ ions, charge i * projection i)
    (chargePos : ∀ i ∈ ions, 0 ≤ charge i)
    (relative : ∀ i ∈ ions, 1 ≤ a * γ i - projection i) :
    (∑ i ∈ ions, charge i) ≤ n := by
  have contracted : n = ∑ i ∈ ions, charge i * (a * γ i - projection i) := by
    calc
      n = a * (n * a) - n * (a ^ 2 - 1) := by ring
      _ = _ := by
        rw [time, space, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
  rw [contracted]
  apply Finset.sum_le_sum
  intro i hi
  simpa using mul_le_mul_of_nonneg_left (relative i hi) (chargePos i hi)

/-- The virtual rest mass is controlled by the proper electron density when
each ion mass has the specified upper bound per unit of positive charge. -/
theorem proper_mass {I : Type*} (ions : Finset I) (mass charge : I → ℝ)
    {ne me ionMax : ℝ} (h : 0 ≤ ionMax)
    (density : (∑ i ∈ ions, charge i) ≤ ne)
    (species : ∀ i ∈ ions, mass i ≤ ionMax * charge i) :
    me * ne + ∑ i ∈ ions, mass i ≤ (me + ionMax) * ne := by
  have bound := Finset.sum_le_sum species
  rw [← Finset.mul_sum] at bound
  linarith [mul_le_mul_of_nonneg_left density h]

/-- With the rest-frame mass-shell Jacobian E/E*, tangent boosts preserve
the one-way number crossing density and the normal stress density. -/
theorem tangent_crossing (pn c E Erest : ℝ) (hE : E ≠ 0) (hR : Erest ≠ 0) :
    c ^ 2 * pn / E * (E / Erest) = c ^ 2 * pn / Erest ∧
    (pn * (c ^ 2 * pn / E)) * (E / Erest) = pn * (c ^ 2 * pn / Erest) := by
  constructor <;> field_simp

/-- Momentum reflection in a tangential direction preserves the crossing
measure and cancels its signed tangential flux. -/
theorem odd_crossing {X : Type*} [MeasurableSpace X] (μ : Measure X) (R : X ≃ᵐ X)
    (hR : MeasurePreserving R μ μ) (a : X → ℝ) (odd : ∀ x, a (R x) = -a x) :
    (∫ x, a x ∂μ) = 0 := by
  have h := hR.integral_comp' a
  simp only [odd, integral_neg] at h
  linarith

/-- Integrate the transformed incident kinetic energy against the
invariant one-way number crossing measure. -/
theorem boosted_gross {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (K tilt : X → ℝ) (hK : Integrable K μ) (ht : Integrable tilt μ)
    (odd : (∫ x, tilt x ∂μ) = 0) (γ rest : ℝ) :
    (∫ x, γ * (K x + tilt x) + (γ - 1) * rest ∂μ) =
       γ * (∫ x, K x ∂μ) + (γ - 1) * rest * μ.real Set.univ := by
  have left : Integrable (fun x => γ * (K x + tilt x)) μ := (hK.add ht).const_mul _
  have right : Integrable (fun _ : X => (γ - 1) * rest) μ := integrable_const _
  rw [integral_add left right, integral_const_mul, integral_add hK ht, odd, add_zero,
    integral_const]
  simp [Measure.real, mul_comm]

/-- A tangent boost increases the gross one-way kinetic flux. -/
theorem boost_power_mono {Q N γ rest : ℝ}
    (hQ : 0 ≤ Q) (hN : 0 ≤ N) (hg : 1 ≤ γ) (hm : 0 ≤ rest) :
    Q ≤ γ * Q + (γ - 1) * rest * N := by
  linarith [mul_nonneg (sub_nonneg.mpr hg) hQ,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hg) hm) hN]

/-- The N-292 virtual common-rest inequality is a lower bound for the
gross physical flux in the wall frame. -/
theorem proper_incidence (w : HarmonicPulseWallExclusion.WallMoments) {lab : ℝ}
    (iso : w.scalar = w.normal) (hot : 429000 ≤ w.scalar) (boost : w.gross ≤ lab) :
    104000000 * w.scalar < 429000 * lab := by
  have bound := (HarmonicPulseWallExclusion.relative_incidence w
    (show 429000 ≤ w.normal by rwa [← iso])).2 iso.le
  linarith only [iso, bound, boost]

/-- N-293's colder electron density trial applied to the virtual mixture
controls proper pressure directly, including after any common averaging. -/
theorem proper_pressure_cap {p Q : ℝ} (power : Q ≤ 600)
    (trial : (3 * 130 - 130 ^ 3 * 0.0000355371) * p - 130 ^ 3 * 0.000436925 ≤ 8 * Q) :
    p < 18.47 := by linarith

/-- If the measured pressure is the laboratory trace, the surviving
fraction allowed to be thermal has a small uniform ceiling. -/
theorem proper_fraction {proper lab : ℝ} (cap : proper < 18.47) (floor : 429000 ≤ lab) :
    proper < 0.00004306 * lab ∧ 0.99995694 * lab < lab - proper := by
  constructor <;> linarith

/-- Two opposite electron boosts can cancel their laboratory current while
their total proper number density is arbitrarily small relative to the ions. -/
theorem electron_pair {γ n drift : ℝ} (hg : 1 < γ) (hn : 0 < n) :
    γ * (n / (2 * γ)) + γ * (n / (2 * γ)) = n ∧
    drift * (n / (2 * γ)) + (-drift) * (n / (2 * γ)) = 0 ∧
    n / (2 * γ) + n / (2 * γ) < n := by
  have pos : 0 < 2 * γ := by linarith
  constructor
  · field_simp
    ring
  constructor
  · ring
  · rw [← add_div, div_lt_iff₀ pos]
    nlinarith [mul_pos hn (sub_pos.mpr hg)]

/-- One-sided rearrangement on an electron momentum ball. The pointwise
sign is supplied by a filled ball and the monotone radial flux cost. -/
theorem filled_ball_minimum {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f ball cost : X → ℝ) {cut : ℝ} (hc : 0 ≤ cut)
    (hf : Integrable f μ) (hb : Integrable ball μ)
    (hcf : Integrable (fun x => cost x * f x) μ)
    (hcb : Integrable (fun x => cost x * ball x) μ)
    (sign : ∀ᵐ x ∂μ, 0 ≤ (cost x - cut) * (f x - ball x))
    (density : (∫ x, ball x ∂μ) ≤ ∫ x, f x ∂μ) :
    (∫ x, cost x * ball x ∂μ) ≤ ∫ x, cost x * f x ∂μ := by
  have point : ∀ᵐ x ∂μ, cost x * ball x - cut * ball x ≤ cost x * f x - cut * f x :=
    sign.mono fun x hx => by linarith
  have h := integral_mono_ae (hcb.sub (hb.const_mul cut)) (hcf.sub (hf.const_mul cut)) point
  simp only [Pi.sub_apply, integral_sub hcb (hb.const_mul cut),
    integral_sub hcf (hf.const_mul cut), integral_const_mul] at h
  linarith [mul_le_mul_of_nonneg_left density hc]

/-- Rounded masses and relativity correction for two explicit radial
Fermi balls. The first tuple bounds number and power at 10650 m/s and
the second does so at 9000 m/s. -/
theorem fermi_trials :
    spinCap * (4 * (22 / 7) / 3) * (9.11e-31 * 10650) ^ 3 < 2.64e22 ∧
    1800 < spinCap * 3.1415 * (9.109e-31) ^ 4 * 10650 ^ 6 /
      (6 * 1.000001 * 2.000001) ∧
    spinCap * (4 * (22 / 7) / 3) * (9.11e-31 * 9000) ^ 3 < 1.59e22 ∧
    600 < spinCap * 3.1415 * (9.109e-31) ^ 4 * 9000 ^ 6 /
      (6 * 1.000001 * 2.000001) := by norm_num [spinCap]

/-- Under a raw electron temperature at most 100 eV the common electron
boost has gamma below 1.001. The energy readout has been divided by
the positive proper electron density. -/
theorem raw_electron_gamma {γ : ℝ} (hγ : 1 ≤ γ)
    (temp : 9.109e-31 * 299792458 ^ 2 * (γ ^ 2 - 1) ≤
      3 * 1.602176634e-17 * γ) : γ < 1.001 := by
  by_contra! h
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ γ + 1.001)]

/-- Current-weighted ion velocity bounds absorb the electron drift rest
energy, allowing the excess of raw ion pressure over its 100 eV budget. -/
theorem raw_pressure_budget {p pe pi ne excess γ : ℝ} (hp : 0 ≤ pe) (hi : 0 ≤ pi)
    (hn : 0 ≤ ne) (hg : 1 ≤ γ) (hupper : γ ≤ 1.001)
    (fluid : p ≤ (1 + 4 / 3 * (γ ^ 2 - 1)) * pe + (1 + γ * 0.00028) * pi)
    (ion : pi ≤ γ * ne * 1.602176634e-17 + excess) (hex : 0 ≤ excess) :
    p ≤ 1.004 * (pe + ne * 1.602176634e-17 + excess) := by
  have gs : γ ^ 2 ≤ 1.001 ^ 2 := sq_le_sq₀ (by linarith) (by norm_num) |>.mpr hupper
  have a : 1 + 4 / 3 * (γ ^ 2 - 1) ≤ (1.004 : ℝ) := by linarith
  have b : 1 + γ * 0.00028 ≤ (1.0003 : ℝ) := by linarith
  nlinarith [mul_le_mul_of_nonneg_right a hp, mul_le_mul_of_nonneg_right b hi,
    mul_le_mul_of_nonneg_right hupper hn]

/-- The N-345 averaged affine normal-stress test and the raw-temperature
budget force enough electrons to fill the 10650 m/s ball under a proposed
1800 W/m² cap. All scalars may be common probability means. -/
theorem hot_raw_electron_density {p pe n Q : ℝ} (floor : 429000 ≤ p) (cap : Q ≤ 1800)
    (normal : 54 * pe - 18 ^ 3 * (0.197 + 6.07e-7 * p) ≤ 8 * Q)
    (raw : p ≤ 1.004 * (pe + n * 1.602176634e-17)) : 2.64e22 < n := by
  linarith

/-- A stationary snapshot or common probability aperture, with the raw
edge readout, exceeds 1800 W/m². The distribution may be the averaged
proper electron spectrum. The two radial integrals come from the single
explicit 10650 m/s occupied ball and its conservative relativistic cost. -/
theorem raw_wall_incidence {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f ball cost : X → ℝ) {p pe n Q cut : ℝ}
    (floor : 429000 ≤ p)
    (normal : 54 * pe - 18 ^ 3 * (0.197 + 6.07e-7 * p) ≤ 8 * Q)
    (raw : p ≤ 1.004 * (pe + n * 1.602176634e-17))
    (hf : Integrable f μ) (hb : Integrable ball μ)
    (hcf : Integrable (fun x => cost x * f x) μ)
    (hcb : Integrable (fun x => cost x * ball x) μ) (hc : 0 ≤ cut)
    (sign : ∀ᵐ x ∂μ, 0 ≤ (cost x - cut) * (f x - ball x))
    (density : (∫ x, f x ∂μ) = n)
    (ballCount : (∫ x, ball x ∂μ) ≤ spinCap * (4 * (22 / 7) / 3) * (9.11e-31 * 10650) ^ 3)
    (ballFlux : spinCap * 3.1415 * (9.109e-31) ^ 4 * 10650 ^ 6 /
      (6 * 1.000001 * 2.000001) ≤ ∫ x, cost x * ball x ∂μ)
    (boost : (∫ x, cost x * f x ∂μ) ≤ Q) : 1800 < Q := by
  by_contra! low
  have enough := hot_raw_electron_density floor low normal raw
  have count : (∫ x, ball x ∂μ) ≤ ∫ x, f x ∂μ := by
    rw [density]
    exact ballCount.trans (fermi_trials.1.le.trans enough.le)
  have filled := filled_ball_minimum μ f ball cost hc hf hb hcf hcb sign count
  exact (not_lt_of_ge low) (fermi_trials.2.1.trans_le (ballFlux.trans (filled.trans boost)))

/-- If an unbounded raw pressure carrier such as ash is present, here
is its necessary surplus over the 100 eV number budget at the nominal cap. -/
theorem ash_surplus {p pe n excess : ℝ} (floor : 429000 ≤ p)
    (normal : pe < 0.000323 * p) (fermi : n ≤ 1.59e22)
    (raw : p ≤ 1.004 * (pe + n * 1.602176634e-17 + excess)) :
    172000 < excess := by linarith

end PlasmaLean.Design.DriftingThermalWall
