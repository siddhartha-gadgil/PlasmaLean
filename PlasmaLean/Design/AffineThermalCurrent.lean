/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.JuttnerPedestal
public import PlasmaLean.Theory.Equilibrium.ScrewPinch
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Isotropic stress in a thermal current layer

The affine tangential-momentum correction is odd. Its density and full
second moment vanish, while the usual Boltzmann virial gives its current.
The deductions below apply to the finite slab and filled cylinder of N-337.
-/

public section
noncomputable section
namespace PlasmaLean.Design.AffineThermalCurrent
open MeasureTheory Filter
open scoped Topology

/-- An odd correction multiplied by any even observable has zero integral
under full inversion of three-dimensional momentum. -/
theorem odd_moment (oddPart observable : (Fin 3 → ℝ) → ℝ)
    (odd : ∀ p, oddPart (-p) = -oddPart p)
    (even : ∀ p, observable (-p) = observable p) :
    (∫ p, oddPart p * observable p) = 0 := by
  have h := integral_neg_eq_self (fun p => oddPart p * observable p) volume
  simp_rw [odd, even, neg_mul, integral_neg] at h
  linarith

/-- A smooth radial regularizer dominates the worst signed canonical
projection. This positivity extends through the actual cold plane. -/
theorem buffer_positive {r y δ H D : ℝ} (proj : y ≤ r) (rad : 0 ≤ r)
    (smooth : 0 < δ) (hH : 0 ≤ H) (hD : 0 < D) :
    0 < H + (Real.sqrt (r ^ 2 + δ ^ 2) - y) / D := by
  have hs := Real.sq_sqrt (show 0 ≤ r ^ 2 + δ ^ 2 by positivity)
  have h : r < Real.sqrt (r ^ 2 + δ ^ 2) := by
    nlinarith [Real.sqrt_nonneg (r ^ 2 + δ ^ 2), sq_pos_of_pos smooth]
  exact add_pos_of_nonneg_of_pos hH (div_pos (sub_pos.mpr (proj.trans_lt h)) hD)

/-- The finite planar interpolation has the pressure-jump potential rise. -/
theorem slab_rise {u d L S : ℝ} (hd : d ≠ 0)
    (jump : d * u + d ^ 2 / 2 = S) :
    u * L + d * L / 2 = S * L / d := by
  rw [← jump]
  field_simp

/-- The reversed initial projection gives a positive interval above the
nominal core fraction in relative slab position. -/
theorem slab_hot {t g : ℝ} (pos : 0 < g) (left : 0 ≤ t)
    (right : t ≤ 1 - 1 / g) : 1 ≤ 1 - t + g * t * (1 - t) := by
  have h : 1 / g ≤ 1 - t := by linarith
  have h' := (div_le_iff₀ pos).mp h
  nlinarith only [mul_nonneg left (sub_nonneg.mpr h')]

/-- The adiabatic internal-energy density lies above its tangent at the
undeformed Jacobian. -/
theorem slab_internal_energy {p J γ : ℝ} (hp : 0 ≤ p) (hJ : 0 < J)
    (gas : 1 < γ) : -p * (J - 1) ≤ p / (γ - 1) * (J ^ (1 - γ) - 1) := by
  have h := mul_le_mul_of_nonpos_right (Real.log_le_sub_one_of_pos hJ)
    (by linarith : 1 - γ ≤ 0)
  have h' := Real.add_one_le_exp (Real.log J * (1 - γ))
  rw [← Real.rpow_def_of_pos hJ] at h'
  have step : -(γ - 1) * (J - 1) ≤ J ^ (1 - γ) - 1 := by linarith
  have scaled := mul_le_mul_of_nonneg_left step (div_nonneg hp (by linarith : 0 ≤ γ - 1))
  convert scaled using 1
  field_simp [sub_ne_zero.mpr gas.ne']

/-- The magnetic energy above its tangent is a square for every finite
Lagrangian deformation with positive Jacobian. -/
theorem slab_magnetic_remainder {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {J μ : ℝ} (hJ : 0 < J) (hμ : 0 < μ) (Y B : E) :
    (‖Y‖ ^ 2 / J - ‖B‖ ^ 2) / (2 * μ) + (J - 1) * ‖B‖ ^ 2 / (2 * μ) -
      (inner ℝ Y B - ‖B‖ ^ 2) / μ = ‖Y - J • B‖ ^ 2 / (2 * μ * J) := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hJ.le]
  field_simp
  ring

/-- After the species-dependent cold correction, every species has the same
relative density. The remaining radial pressure gives a strict hot floor. -/
theorem densities_and_floor {H η b mean D C : ℝ}
    (hk : 0 ≤ η + b / D) (core : 1 ≤ H) (extra : 0 < C) :
    H + mean / D + (η + (b - mean) / D) = H + (η + b / D) ∧
    15 < (15 * (1 + (η + b / D)) * H + C) / (H + (η + b / D)) := by
  constructor
  · ring
  · apply (lt_div_iff₀ (by linarith : 0 < H + (η + b / D))).mpr
    nlinarith only [extra, mul_nonneg hk (sub_nonneg.mpr core)]

/-- The kinetic-energy virial on one Cartesian momentum fibre, including
the derivative of the kinetic energy. Summing this and the usual three
pressure virials gives the sharp compulsory wall-flux term. -/
theorem weighted_virial {f v K : ℝ → ℝ} {θ : ℝ} (temp : 0 < θ)
    (boltzmann : ∀ p, HasDerivAt f (-(v p * f p) / θ) p)
    (energy : ∀ p, HasDerivAt K (v p) p)
    (kint : Integrable (fun p => K p * f p))
    (pint : Integrable (fun p => p * v p * f p))
    (kpint : Integrable (fun p => K p * p * v p * f p))
    (left : Tendsto (fun p => K p * p * f p) atBot (𝓝 0))
    (right : Tendsto (fun p => K p * p * f p) atTop (𝓝 0)) :
    (∫ p, K p * p * v p * f p) = θ * ((∫ p, K p * f p) + ∫ p, p * v p * f p) := by
  have der (p : ℝ) : HasDerivAt (fun q => K q * q * f q)
      (K p * f p + p * v p * f p - θ⁻¹ * (K p * p * v p * f p)) p := by
    have h := ((energy p).mul (hasDerivAt_id p)).mul (boltzmann p)
    change HasDerivAt (fun q => K q * q * f q)
      ((v p * p + K p * 1) * f p + K p * p * (-(v p * f p) / θ)) p at h
    convert h using 1
    rw [div_eq_mul_inv]
    ring
  have h := integral_of_hasDerivAt_of_tendsto der
    ((kint.add pint).sub (kpint.const_mul θ⁻¹)) left right
  have sumInt : Integrable (fun p => K p * f p + p * v p * f p) := kint.add pint
  rw [integral_sub sumInt (kpint.const_mul θ⁻¹), integral_add kint pint,
    integral_const_mul, sub_self] at h
  field_simp [temp.ne'] at h
  linarith

/-- The first two normalized Gamma-envelope moment bounds at the hottest
admitted dimensionless Jüttner temperature. -/
theorem energy_envelope {τ : ℝ} (h₀ : 0 ≤ τ) (hτ : τ ≤ 0.03) :
    3 / 2 + (5 / 4) * τ * (15 / 4) + (τ ^ 2 / 4) * (105 / 8) < 1.65 ∧
    15 / 4 + (5 / 4) * τ * (105 / 8) + (τ ^ 2 / 4) * (945 / 16) < 5 := by
  have sq := mul_self_le_mul_self h₀ hτ
  constructor <;> nlinarith

/-- SI magnetic rigidity squared with the largest D/T/e rest energy in keV. -/
theorem rigidity_bound {θ M c X₁ X₂ : ℝ}
    (θ₀ : 0 ≤ θ) (hot : θ ≤ 15.00002) (trit : M ≤ 2810000)
    (light : 299000000 ≤ c) (x₁ : 0 ≤ X₁) (ex : X₁ ≤ 1.65)
    (x₂ : 0 ≤ X₂) (ex₂ : X₂ ≤ 5) :
    10 ^ 6 * (θ ^ 2 * X₂ + 2 * M * θ * X₁) / c ^ 2 + (0.000001) ^ 2 < 0.0017 := by
  have num : θ ^ 2 * X₂ + 2 * M * θ * X₁ ≤
      (15.00002 : ℝ) ^ 2 * 5 + 2 * 2810000 * 15.00002 * 1.65 := by gcongr
  have den : (299000000 : ℝ) ^ 2 ≤ c ^ 2 := by gcongr
  have pos : 0 < c ^ 2 := by positivity
  apply (lt_sub_iff_add_lt).mp
  apply (div_lt_iff₀ pos).mpr
  nlinarith only [num, den]

/-- Cauchy–Schwarz gives the required radial buffer and mixed energy moment. -/
theorem buffer_bounds {b xb b₂ x₂ : ℝ}
    (rad : 0 ≤ b₂) (squares : b ^ 2 ≤ b₂)
    (mixed : xb ^ 2 ≤ x₂ * b₂) (hr : b₂ < 0.0017) (hx : x₂ ≤ 5) :
    b < 0.05 ∧ xb < 0.10 := by
  have h := mul_le_mul_of_nonneg_right hx rad
  constructor <;> nlinarith

/-- Outer-wall readouts for the chosen smooth, occupied edge in SI flux
units and keV species temperature. -/
theorem operating_wall {θ : ℝ} (hot : θ ≤ 15.00002) :
    (0.001 + 2 * θ * 0.10 / (3 * 30000000 * (0.000001 + 0.05 / 30000000)) < 0.035) ∧
    (480652.9902 * ((3 / 4) * 2.65 * (1000 * θ) +
        0.000001 * 300000000 * 1.65 / 4) / 30000000 < 479.7) ∧
    ((2 * 10 ^ 20 : ℝ) * (0.000001 + 0.05 / 30000000) * (1.602176634 / 10 ^ 19) *
        300000000 * 0.0046 / 4 < 11.1) := by
  constructor
  · have denom : (3 * 30000000 * (0.000001 + 0.05 / 30000000) : ℝ) = 90.15 := by norm_num
    rw [denom]
    calc
      _ ≤ 0.001 + 2 * (15.00002 : ℝ) * 0.10 / 90.15 := by gcongr
      _ < _ := by norm_num
  constructor
  · linarith
  · norm_num

/-- The pressure and energy virials give a geometry-independent lower
bound for a radial buffer supporting the full affine thermal dipole at
the wall. Combine it with the end-field rise to price the slab width. -/
theorem necessary_scale {D L d S θ Q : ℝ} (hD : 0 < D)
    (hot : 15000 ≤ θ) (flux : (15 / 8) * 480652.9902 * θ / D ≤ Q)
    (cap : Q ≤ 600) (jump : S * L = D * d) (pressure : 0 < S) (strength : S ≤ 0.605)
    (diff : 1.25 ≤ d) : 22500000 < D ∧ 46000000 < L := by
  have scaled := (div_le_iff₀ hD).mp (flux.trans cap)
  have h : 22500000 < D := by linarith
  have p := mul_le_mul_of_nonneg_left diff hD.le
  by_cases lp : 0 ≤ L
  · have q := mul_le_mul_of_nonneg_right strength lp
    exact ⟨h, by linarith⟩
  · have q := mul_nonpos_of_nonneg_of_nonpos pressure.le (le_of_not_ge lp)
    linarith

/-- On a filled cylinder the canonical angular momentum carries an extra
factor of radius. The axis-to-edge potential excursion exceeds the planar
one by exactly the hoop-stress term. -/
theorem cylinder_excursion {β v S : ℝ} (hS : S ≠ 0)
    (jump : 5 * β + (β ^ 2 + v ^ 2) / 2 = S) :
    (5 * β + v ^ 2 + β ^ 2 / 2) / S = 1 + v ^ 2 / (2 * S) := by
  field_simp
  linarith

/-- The radial coil-free profile is monotone all the way to the axis. -/
theorem cylinder_monotone {β v t₁ t₂ : ℝ} (axial : -0.11 ≤ β)
    (twist : 1.6 ≤ v ^ 2) (axis : 0 ≤ t₁) (order : t₁ < t₂) :
    (5 * β + v ^ 2) * t₁ + β ^ 2 * t₁ ^ 2 / 2 <
    (5 * β + v ^ 2) * t₂ + β ^ 2 * t₂ ^ 2 / 2 := by
  have h : 0 < 5 * β + v ^ 2 := by linarith
  have sq := mul_self_le_mul_self axis order.le
  have h₁ := mul_lt_mul_of_pos_left order h
  have h₂ := mul_le_mul_of_nonneg_left sq (sq_nonneg β)
  nlinarith only [h₁, h₂]

/-- Ampère's equations hold through the axis for the quadratic axial
field and linear poloidal field, in conservative cylindrical form. -/
theorem cylinder_ampere {β v W S D d : ℝ} (hW : W ≠ 0)
    (hD : D ≠ 0) (hd : d ≠ 0) (scale : W * S = 2 * D * d) (r : ℝ) :
    HasDerivAt (fun x => 5 + β * x ^ 2 / W ^ 2)
      (S / D * (β / d) * (r / W)) r ∧
    HasDerivAt (fun x => v * x ^ 2 / W) (r * (S / D) * (v / d)) r := by
  constructor
  · convert ((((hasDerivAt_pow 2 r).const_mul β).div_const (W ^ 2)).const_add 5) using 1
    field_simp
    linear_combination β * r * scale
  · convert (((hasDerivAt_pow 2 r).const_mul v).div_const W) using 1
    field_simp
    linear_combination v * r * scale

/-- The finite cylinder has scalar pressure balance including the magnetic
hoop term, for every radius fraction squared. -/
theorem cylinder_radial_balance (β v t : ℝ) :
    -(5 * β + v ^ 2 + β ^ 2 * t) + β * (5 + β * t) + v ^ 2 = 0 := by ring

/-- The explicit filled cylinder fails the necessary Suydam inequality
at every positive radius, independently of the physical dilation. -/
theorem cylinder_suydam {β v W μ r : ℝ} (wall : 0 < W) (perm : 0 < μ)
    (radius : 0 < r) (turn : v ≠ 0) (guide : 5 + β * (r / W) ^ 2 ≠ 0)
    (slope : 0 < 5 * β + v ^ 2) :
    PlasmaLean.Equilibrium.ScrewPinch.suydamQuantity μ
      (fun x => -2 * x * (5 * β + v ^ 2 + β ^ 2 * (x / W) ^ 2) / (μ * W ^ 2))
      (fun x => v * x / W) (fun x => (5 + β * (x / W) ^ 2) ^ 2)
      (fun _ => v / W) (fun x => 4 * (5 + β * (x / W) ^ 2) * β * x / W ^ 2) r < 0 := by
  unfold PlasmaLean.Equilibrium.ScrewPinch.suydamQuantity
    PlasmaLean.Equilibrium.ScrewPinch.shearRatio
  let z := 5 + β * (r / W) ^ 2
  have hz : z ≠ 0 := guide
  have shear : 1 / r + (4 * z * β * r / W ^ 2) / (2 * z ^ 2) - v / W / (v * r / W) =
      2 * β * r / (W ^ 2 * z) := by
    field_simp [hz, turn, radius.ne', wall.ne']
    ring
  change r * z ^ 2 * _ ^ 2 / (8 * μ) + _ < 0
  rw [shear]
  have sign : 0 < 2 * (5 * β + v ^ 2) + 3 / 2 * β ^ 2 * (r / W) ^ 2 := by positivity
  calc
    _ = -(2 * (5 * β + v ^ 2) + 3 / 2 * β ^ 2 * (r / W) ^ 2) * r / (μ * W ^ 2) := by
      field_simp [hz, perm.ne', wall.ne']
      ring
    _ < 0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr sign) radius)
      (by positivity)

open PlasmaLean.Equilibrium.ScrewPinch PlasmaLean.Stability in
/-- Every neighborhood in the local interchange model contains a regular
endpoint-vanishing trial with negative energy. -/
theorem cylinder_local_mode {β v W μ r c ε : ℝ} (wall : 0 < W) (perm : 0 < μ)
    (radius : 0 < r) (turn : v ≠ 0) (guide : 5 + β * (r / W) ^ 2 ≠ 0)
    (slope : 0 < 5 * β + v ^ 2) (weight : 0 < c) (tol : 0 < ε) :
    ∃ x₀ x₁ : ℝ, ∃ ξ ξ' : ℝ → ℝ, 0 < x₀ ∧ x₀ ≤ x₁ ∧ x₁ < ε ∧ C1On ξ ξ' x₀ x₁ ∧
      ξ x₀ = 0 ∧ ξ x₁ = 0 ∧
      suydamForm (localF μ c (fun x => v * x / W) (fun x => (5 + β * (x / W) ^ 2) ^ 2)
        (fun _ => v / W) (fun x => 4 * (5 + β * (x / W) ^ 2) * β * x / W ^ 2) r)
        (localG c (fun x => -2 * x * (5 * β + v ^ 2 + β ^ 2 * (x / W) ^ 2) / (μ * W ^ 2)) r)
        x₀ x₁ ξ ξ' < 0 :=
  localized_unstable perm weight radius.le (sq_nonneg _)
    (cylinder_suydam wall perm radius turn guide slope) tol

end PlasmaLean.Design.AffineThermalCurrent
