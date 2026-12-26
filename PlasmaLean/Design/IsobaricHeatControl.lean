/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.IgnitionForceBalance
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic

/-!
# Energy control in a pressure-matched reacting fluid

An initially empty alpha population limits the first-order power of a regular
collector. The alternative local thermodynamic equilibrium construction
explicitly transfers energy and momentum to a recipient at each reaction.
The reduced burn rate is an independent input for the modified channel.
-/

public section
namespace PlasmaLean.Design.IsobaricHeatControl

open Set MeasureTheory

/-- Finite removal power per existing alpha and no alpha at launch allow
only a quadratic cumulative extraction over short times. -/
theorem empty_ash_power {T birth cap : ℝ} (ash power : ℝ → ℝ) (hT : 0 ≤ T)
    (hcap : 0 ≤ cap) (hcount : ∀ t ∈ Icc 0 T, ash t ≤ birth * t)
    (hp : ∀ t ∈ Icc 0 T, power t ≤ cap * ash t)
    (hi : IntervalIntegrable power volume 0 T) :
    (∫ t in 0..T, power t) ≤ cap * birth * T ^ 2 / 2 := by
  have h := intervalIntegral.integral_mono_on (μ := volume) hT hi
    ((show Continuous (fun t : ℝ => cap * birth * t) by fun_prop).intervalIntegrable 0 T)
    (fun t ht => (hp t ht).trans (by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left (hcount t ht) hcap))
  rw [intervalIntegral.integral_const_mul, integral_id] at h
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at h
  linarith only [h]

/-- A source of first-order cumulative pressure cannot be canceled by a
quadratic removal budget over all sufficiently short positive times. -/
theorem finite_rate_misses_ignition {a k t need removal : ℝ} (ht : 0 < t)
    (hshort : k * t < a) (hs : a * t ≤ need) (hr : removal ≤ k * t ^ 2) :
    removal < need := by
  nlinarith only [hs, hr, mul_pos ht (sub_pos.mpr hshort)]

/-- At fixed 15 keV, neutral preseeded ash displaces D and T when the
initial pressure is kept fixed. Here f is each fuel density in units of n₀. -/
theorem preseed_fuel_cost {f z electrons : ℝ} (neutral : electrons = 2 * f + 2 * z)
    (pressure : 2 * f + z + electrons = 4) : f = 1 - 3 * z / 4 := by
  linarith

/-- Arbitrary redistribution of charged momenta cannot maintain equal hot
and cold pressure without this four-percent energy transfer. Quantities are
keV per common reference number, measured separately in each region. -/
theorem hot_cold_transfer {Uh Uc Q Lh Ac : ℝ} (hot : 210.8 - Lh ≤ Uh)
    (cold : Uc < 90.012 + Ac) (massShellHot : Uh ≤ 2 * Q) (massShellCold : Q ≤ Uc) :
    30.776 < Lh + 2 * Ac := by
  linarith

/-- A finite energy-conserving receiver requires a genuine four-momentum
sink. For collinear slowing of an alpha, adding one stationary target at
least as massive leaves enough invariant mass for the outgoing target. -/
theorem recoil_invariant {m target K K' p p' : ℝ} (hm : 0 ≤ m) (ht : m ≤ target)
    (hK : 0 ≤ K') (hslow : K' ≤ K) (hp : 0 ≤ p) (hp' : 0 ≤ p')
    (shell : p ^ 2 = K * (K + 2 * m)) (shell' : p' ^ 2 = K' * (K' + 2 * m)) :
    target ^ 2 ≤ (target + (K - K')) ^ 2 - (p - p') ^ 2 := by
  have hk0 : 0 ≤ K := hK.trans hslow
  have hprod : ((K + 2 * m) * K') ^ 2 ≤ (p * p') ^ 2 := by
    rw [mul_pow p p', shell, shell']
    nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg (show 0 ≤ 2 * m by positivity)
      (show 0 ≤ K + 2 * m by positivity)) hK) (sub_nonneg.mpr hslow)]
  have hab : (K + 2 * m) * K' ≤ p * p' := by
    nlinarith only [hprod, mul_nonneg hp hp', mul_nonneg (show 0 ≤ K + 2 * m by positivity) hK]
  nlinarith only [shell, shell', hab, mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hslow)]

/-- In the combined recipient centre of momentum, give the photon energy k
and the target the opposite momentum. Its outgoing rest mass is unchanged. -/
theorem receiver_photon_split {inv target : ℝ} (hi : 0 < inv) (hm : 0 ≤ target)
    (ht : target ≤ inv) :
    let k := (inv ^ 2 - target ^ 2) / (2 * inv)
    0 ≤ k ∧ 0 < inv - k ∧ (inv - k) ^ 2 - k ^ 2 = target ^ 2 := by
  dsimp
  have hd : 0 < 2 * inv := by positivity
  constructor
  · apply div_nonneg _ hd.le
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (add_nonneg hi.le hm)]
  constructor
  · apply sub_pos.mpr
    apply (div_lt_iff₀ hd).mpr
    nlinarith only [sq_pos_of_pos hi, sq_nonneg target]
  · field_simp
    ring

/-- Differentiating the actual LTE energy along its reaction coordinate.
The abundances, thermal spectra, and temperature are all differentiated. -/
theorem lte_stock_tangent {ι : Type*} [Fintype ι] (n u : ι → ℝ → ℝ) {θ : ℝ → ℝ} {x dθ : ℝ}
    (dn cv : ι → ℝ) (hn : ∀ i, HasDerivAt (n i) (dn i) x)
    (hu : ∀ i, HasDerivAt (u i) (cv i) (θ x)) (ht : HasDerivAt θ dθ x) :
    HasDerivAt (fun y => ∑ i : ι, n i y * u i (θ y))
      (∑ i : ι, (dn i * u i (θ x) + n i x * (cv i * dθ))) x := by
  apply HasDerivAt.fun_sum
  intro i _
  exact (hn i).mul ((hu i).comp x ht)

/-- Bounds for the specific heat estimate from the scaled Jüttner radial
gamma moments, uniform for θ/(mc²) at most 0.04. -/
theorem heat_capacity_upper {τ cv : ℝ} (ht : 0 ≤ τ) (htmax : τ ≤ 0.04)
    (bound : cv ≤ 15 / 4 + (5 / 4) * τ * (105 / 8) + τ ^ 2 / 4 * (945 / 16)) :
    cv < 4.5 := by
  nlinarith only [bound, htmax,
    mul_nonneg (sub_nonneg.mpr htmax) (add_nonneg (by norm_num : (0 : ℝ) ≤ 0.04) ht)]

/-- Each fuel mean has less than 0.00042 keV relativistic excess over
1.5θ for the whole controlled range. -/
theorem fuel_defect {θ m D : ℝ} (ht : 0 ≤ θ) (hmax : θ ≤ 20) (hm : 1800000 ≤ m)
    (hD : D ≤ 15 * θ ^ 2 / (8 * m - 6 * θ)) : D < 0.00042 := by
  have hd : 0 < 8 * m - 6 * θ := by linarith
  apply hD.trans_lt
  apply (div_lt_iff₀ hd).mpr
  nlinarith only [hm, hmax, mul_nonneg (sub_nonneg.mpr hmax)
    (add_nonneg (by norm_num : (0 : ℝ) ≤ 20) ht)]

/-- Required kinetic-energy increment per unit burn at fixed pressure.
The heat capacity is averaged over the charged particles. -/
theorem energy_tangent {θ cv uD uT uA dU : ℝ} (ht : 0 ≤ θ) (hmax : θ ≤ 20)
    (cvlo : 1.5 ≤ cv) (cvhi : cv ≤ 4.5)
    (fuello : 3 * θ ≤ uD + uT) (fuelhi : uD + uT < 3 * θ + 0.001)
    (ashlo : 1.5 * θ ≤ uA) (ashhi : uA ≤ 3 * θ)
    (energy : dU = θ * cv + uA - uD - uT) : -0.001 < dU ∧ dU ≤ 90 := by
  constructor <;> nlinarith only [energy, hmax, fuello, fuelhi, ashlo, ashhi,
    mul_le_mul_of_nonneg_left cvlo ht, mul_le_mul_of_nonneg_left cvhi ht]

/-- After an ordinary binary birth the positive retained alpha energy and
the positive load delivered to the receiver close energy exactly. -/
theorem controlled_event {parent alpha dU : ℝ} (plo : 8 ≤ parent) (phi : parent ≤ 400)
    (alo : 1400 < alpha) (dlo : -0.001 < dU) (dhi : dU ≤ 90) :
    0 < parent + dU ∧ parent + dU ≤ 490 ∧ 0 < alpha - (parent + dU) ∧
    (parent + dU - parent) + (alpha - (parent + dU)) = alpha - parent := by
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  · ring

theorem mean_receiver_load {charged dU : ℝ} (lo : 3020 ≤ charged) (hi : charged ≤ 4110)
    (dl : -0.001 ≤ dU) (dh : dU ≤ 90) : 2930 ≤ charged - dU ∧ charged - dU < 4111 := by
  constructor <;> linarith

/-- If untouched primaries still burn, the hit fraction has a necessary
floor even when each successful device removes all the alpha energy. -/
theorem minimum_hit_fraction {hit removed : ℝ} (demand : 2930 ≤ removed)
    (cap : removed ≤ 6700 * hit) : 293 / 670 ≤ hit := by
  linarith

/-- Frozen LTE compressions have positive bulk modulus for any fixed
composition allowed by the surrogate. -/
theorem frozen_compressibility {p cv : ℝ} (hp : 0 ≤ p) (hc : 0 < cv) (hmax : cv ≤ 4.5) :
    (11 / 9) * p ≤ p * (1 + 1 / cv) := by
  have h : (2 / 9 : ℝ) ≤ 1 / cv := (le_div_iff₀ hc).mpr (by linarith)
  nlinarith only [mul_le_mul_of_nonneg_left h hp]

/-- The controlled EOS pressure satisfies the project's actual static field
equation on the same harmonic field at any frozen time. -/
theorem lte_wall_balance {Ω : Set Fields.Space} {H : Fields.Space → Fields.Space} {μ j p₀ : ℝ}
    (hμ : 0 < μ) (vac : Vacuum.VacuumField Ω H) (N : Fields.Space → ℝ)
    (hj : j ≠ 0) (hN : ∀ x, N x ≠ 0) :
    VacuumPressure.BalanceOn μ H (fun x => j * N x * (p₀ / (j * N x))) Ω := by
  have he (x) : j * N x * (p₀ / (j * N x)) = p₀ := by field_simp [hj, hN x]
  simp_rw [he]
  exact VacuumPressure.constant_balanceOn_of_vacuum hμ vac _

/-- A certified lower rate for the modified channel drives a genuine
continuously differentiable hot burn to 5.5 percent before the stated deadline. -/
theorem hot_gate (b db : ℝ → ℝ) (start : b 0 = 0) (cont : ContinuousOn b (Icc 0 6.7))
    (der : ∀ t ∈ Ioo 0 6.7, HasDerivAt b (db t) t)
    (rate : ∀ t ∈ Ioo 0 6.7, b t ≤ 0.055 → 0.008745 * (1 - b t) ^ 2 ≤ db t) :
    ∃ t ∈ Icc 0 6.7, 0.055 < b t := by
  by_contra! small
  have nz (x : ℝ) (hx : x ∈ Icc 0 6.7) : 1 - b x ≠ 0 := by linarith [small x hx]
  have hc : ContinuousOn (fun t => (1 - b t)⁻¹) (Icc 0 6.7) :=
    (continuousOn_const.sub cont).inv₀ nz
  have hdiff : DifferentiableOn ℝ (fun t => (1 - b t)⁻¹) (Ioo 0 6.7) := by
    intro t ht
    have h := ((der t ht).const_sub 1).inv (nz t ⟨ht.1.le, ht.2.le⟩)
    exact h.differentiableAt.differentiableWithinAt
  obtain ⟨t, ht, hm⟩ := exists_deriv_eq_slope (fun t => (1 - b t)⁻¹)
    (by norm_num : (0 : ℝ) < 6.7) hc hdiff
  have hh : deriv (fun s => (1 - b s)⁻¹) t = - -db t / (1 - b t) ^ 2 :=
    (((der t ht).const_sub 1).inv (nz t ⟨ht.1.le, ht.2.le⟩)).deriv
  rw [hh] at hm
  have ht' := rate t ht (small t ⟨ht.1.le, ht.2.le⟩)
  have tend := small 6.7 (by constructor <;> norm_num)
  have hpos : 0 < 1 - b 6.7 := by linarith
  have hder : 0.008745 ≤ db t / (1 - b t) ^ 2 :=
    (le_div_iff₀ (sq_pos_of_ne_zero (nz t ⟨ht.1.le, ht.2.le⟩))).mpr ht'
  simp only [start, sub_zero, inv_one, neg_neg] at hm
  have he : (1 - b 6.7)⁻¹ ≤ 1 / 0.945 :=
    (inv_anti₀ (by norm_num : (0 : ℝ) < 0.945) (by linarith)).trans_eq (by ring)
  norm_num at hm he
  linarith

/-- Whole-vessel ledger in keV per n₀V₁. The extra 2.56 keV is the maximum
certified allowance in this example after outward rounding. -/
theorem gain_five_margin {startup extra release : ℝ}
    (hs : startup ≤ 91.70 * 1.00034 ^ 2) (he : extra ≤ 2.56)
    (hr : 17500 * 0.055 * 0.70 ^ 2 ≤ release) : 5 * (startup + extra) < release := by
  linarith

end PlasmaLean.Design.IsobaricHeatControl
