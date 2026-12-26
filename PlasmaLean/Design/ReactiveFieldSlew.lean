/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.BurnEquilibriumDistance
public import PlasmaLean.Design.SlowProfileTransport
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-! # Magnetic response between two times of a finite reacting equilibrium

The difference of two interior weak force balances removes the preloaded
magnetic stress. Faraday's law tests the required change against the curl of
a fixed spatial field. The field at ignition may already carry plasma current.
-/
public section
noncomputable section
namespace PlasmaLean.Design.ReactiveFieldSlew
open MeasureTheory Set
open scoped RealInnerProductSpace

/-- Opposite signed changes in the D and electron spectra preserve total
momentum density pointwise in the momentum integrand and preserve positivity. -/
theorem preload_pair {D e g : ℝ} (small : |g| ≤ min D e) :
    0 ≤ D + g ∧ 0 ≤ e - g ∧ (D + g) + (e - g) = D + e := by
  have d := small.trans (min_le_left _ _)
  have h := small.trans (min_le_right _ _)
  exact ⟨by linarith only [(abs_le.mp d).1], by linarith only [(abs_le.mp h).2], by ring⟩

/-- Every even observable, including each species' density, energy and
stress entries, retains its original integral under the odd current loading. -/
theorem preload_even_moment {X : Type*} [MeasurableSpace X] (m : Measure X)
    (flip : X ≃ᵐ X) (hm : MeasurePreserving flip m m) (test base g : X → ℝ)
    (even : ∀ p, test (flip p) = test p) (odd : ∀ p, g (flip p) = -g p)
    (ib : Integrable (fun p => test p * base p) m) (ig : Integrable (fun p => test p * g p) m) :
    (∫ p, test p * (base p + g p) ∂m) = ∫ p, test p * base p ∂m := by
  have zero := SlowProfileTransport.frozen_window_flux m flip hm test g (fun _ => 1)
    even odd (fun _ => rfl)
  simp only [mul_one] at zero
  simp_rw [mul_add]
  rw [integral_add ib ig, zero, add_zero]

/-- A ceiling on the cumulative burn bounds the matched temperature at all
earlier times for which the burn is monotone. Energies are keV per initial pair. -/
theorem temperature_ceiling {b θ U upper cap : ℝ} (hθ : 0 ≤ θ)
    (hb : b ≤ upper) (n : upper < 4) (thermal : 1.5 * (4 - b) * θ ≤ U)
    (energy : U ≤ 91.7 + 4110 * b) (test : 91.7 + 4110 * upper ≤ 1.5 * (4 - upper) * cap) :
    θ ≤ cap := by
  apply le_of_mul_le_mul_left (a := 1.5 * (4 - upper)) _ (by linarith only [n])
  linarith only [mul_nonneg (sub_nonneg.mpr hb) hθ, thermal, energy, hb, test]

/-- The three temperature ceilings used before comparing the kinetic pressure
with the energy-only bound at larger burn. -/
theorem matched_caps {b θ U : ℝ} (hθ : 0 ≤ θ) (thermal : 1.5 * (4 - b) * θ ≤ U)
    (energy : U ≤ 91.7 + 4110 * b) :
    (b ≤ 0.02 → θ ≤ 30) ∧ (b ≤ 0.04 → θ ≤ 44) ∧ (b ≤ 0.05 → θ ≤ 62) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro hb
  all_goals exact temperature_ceiling hθ hb (by norm_num) thermal energy (by norm_num)

/-- Electron defect bound on the lowest temperature interval. Higher
temperature and ion bounds are supplied by CoupledCollisionalBurn. -/
theorem cold_defect {θ m d : ℝ} (hm : 510 ≤ m) (ht : θ ∈ Icc (0 : ℝ) 30) (hd : 0 ≤ d)
    (thermal : (8 * m - 6 * θ) * d ≤ 15 * θ ^ 2) : d ≤ 3.47 :=
  CoupledCollisionalBurn.defect_at_ceiling hm ht.1 ht.2 hd (by norm_num) thermal (by norm_num)

/-- Bounds on the total kinetic-minus-half-pressure-trace defect summed over
surviving fuel, electrons, refreshed ash and bounded unrefreshed births. -/
theorem total_defect {b upper electron ion D : ℝ} (hb : b ≤ upper)
    (d : D ≤ 2 * electron + (2 + upper) * ion + 6.1 * b) :
    (upper = 0.02 → electron ≤ 3.47 → ion ≤ 0.005 → D < 7.1) ∧
    (upper = 0.04 → electron ≤ 7.62 → ion ≤ 0.005 → D < 16) ∧
    (upper = 0.05 → electron ≤ 15.6 → ion ≤ 0.005 → D < 32) := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl he hi <;> linarith only [hb, d, he, hi]

/-- On the independently fixed 1.5 s clock the closed, isotropic responding
core exceeds 637 kPa, even if the four-percent crossing took place earlier. -/
theorem fixed_clock_pressure {b U D p : ℝ} (burn : 0.0121 ≤ b)
    (hot : 90 + 3020 * b ≤ U) (shell : 0 ≤ U - 2 * D)
    (d₁ : b ≤ 0.02 → D ≤ 7.1) (d₂ : b ≤ 0.04 → D ≤ 16) (d₃ : b ≤ 0.05 → D ≤ 32)
    (trace : p = (2 / 3) * 5e19 * 1.602176634e-16 * (U - D)) :
    637000 < p := by
  by_cases h₁ : b ≤ 0.02
  · linarith only [burn, hot, d₁ h₁, trace]
  by_cases h₂ : b ≤ 0.04
  · linarith only [h₁, hot, d₂ h₂, trace]
  by_cases h₃ : b ≤ 0.05
  · linarith only [h₂, hot, d₃ h₃, trace]
  linarith only [h₃, hot, shell, trace]

/-- Four pressure observations each allow 1 kPa of local model error plus
10 kPa measurement error. The cold reference may have any constant pressure. -/
theorem contrast_change {hot₀ hot₁ cold₀ cold₁ cold : ℝ} (h₀ : hot₀ ≤ 480653 + 11000)
    (h₁ : 637000 - 11000 ≤ hot₁) (c₀ : cold - 11000 ≤ cold₀) (c₁ : cold₁ ≤ cold + 11000) :
    112000 ≤ (hot₁ - cold₁) - (hot₀ - cold₀) := by linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two possibly current-carrying scalar equilibria on the same bore.
The magnetic field, wall tractions, and pressures in the transition may vary. -/
theorem subtract_balance (A : E →L[ℝ] E) (B₀ B₁ : E) {μ f g₀ g₁ : ℝ}
    (initial : 2 * μ * f * g₀ + ⟪B₀, A B₀⟫ = 0)
    (final : 2 * μ * f * g₁ + ⟪B₁, A B₁⟫ = 0) :
    2 * μ * f * (g₁ - g₀) = ⟪B₀, A B₀⟫ - ⟪B₁, A B₁⟫ := by
  linarith only [initial, final]

/-- Required magnetic-stress change in T² for the two endpoint measurements. -/
theorem stress_floor {μ f g : ℝ} (hm : 1.25e-6 ≤ μ) (hf : 0.277 ≤ f) (hg : 112000 ≤ g) :
    0.07756 ≤ 2 * μ * f * g := by
  calc
    (0.07756 : ℝ) = 2 * 1.25e-6 * 0.277 * 112000 := by norm_num
    _ ≤ 2 * μ * f * g := by gcongr

/-- A preload of as much as 5.2 T in the bore has no effect on the need
for more than 7.4 mT further change over this operating interval. -/
theorem required_motion (A : E →L[ℝ] E) (B₀ B₁ : E) (op : ‖A‖ ≤ 1.000001)
    (start : ‖B₀‖ ≤ 5.2) (cost : 0.07756 ≤ ⟪B₀, A B₀⟫ - ⟪B₁, A B₁⟫) :
    0.0074 < ‖B₁ - B₀‖ := by
  by_contra! small
  have est := BurnEquilibriumDistance.magnetic_stress_price A B₀ (B₁ - B₀)
  rw [add_sub_cancel] at est
  have upper : ‖A‖ * (2 * ‖B₀‖ * ‖B₁ - B₀‖ + ‖B₁ - B₀‖ ^ 2) ≤
      1.000001 * (2 * 5.2 * 0.0074 + 0.0074 ^ 2) := by gcongr
  linarith only [cost, (abs_le.mp est).1, upper]

/-- A candidate may vary the amplitude of its initial field. If the signed
cut flux stays fixed, the residual from this fit must pay for the change on
the bore or carry cut flux itself. The two measurements have different domains. -/
theorem amplitude_fit_price {V : Type*} [AddCommGroup V] [Module ℝ V]
    (bore : V →ₗ[ℝ] E) (flux : V →ₗ[ℝ] ℝ) (B₀ B₁ : V) (a : ℝ)
    (stored : flux B₁ = flux B₀) (nonzero : flux B₀ ≠ 0) (start : ‖bore B₀‖ ≤ 5.2)
    (motion : 0.0074 < ‖bore B₁ - bore B₀‖) :
    0.0074 < ‖bore (B₁ - a • B₀)‖ + 5.2 * |flux (B₁ - a • B₀) / flux B₀| := by
  have relative : flux (B₁ - a • B₀) / flux B₀ = 1 - a := by
    rw [map_sub, map_smul, stored, smul_eq_mul]
    field_simp
  have split : bore B₁ - bore B₀ = bore (B₁ - a • B₀) + (a - 1) • bore B₀ := by
    rw [map_sub, map_smul, sub_smul, one_smul]
    abel
  have upper := norm_add_le (bore (B₁ - a • B₀)) ((a - 1) • bore B₀)
  rw [norm_smul, Real.norm_eq_abs, abs_sub_comm a 1] at upper
  rw [split] at motion
  rw [relative]
  linarith only [motion, upper, mul_le_mul_of_nonneg_left start (abs_nonneg (1 - a))]

/-- Even trial equilibria are excluded if they fit two fields of a slowly
responding pulse with 3.2 mT RMS error at each endpoint. -/
theorem no_snapshot_pair (A : E →L[ℝ] E) (P₀ P₁ : E) {μ f g₀ g₁ : ℝ}
    (op : ‖A‖ ≤ 1.000001) (hm : 1.25e-6 ≤ μ) (hf : 0.277 ≤ f)
    (obs : 112000 ≤ g₁ - g₀) (slow : ‖P₁ - P₀‖ ≤ 0.001) :
    ¬ ∃ B₀ B₁ : E, ‖B₀‖ ≤ 5.2 ∧ ‖B₀ - P₀‖ ≤ 0.0032 ∧ ‖B₁ - P₁‖ ≤ 0.0032 ∧
      2 * μ * f * g₀ + ⟪B₀, A B₀⟫ = 0 ∧ 2 * μ * f * g₁ + ⟪B₁, A B₁⟫ = 0 := by
  rintro ⟨B₀, B₁, start, c₀, c₁, h₀, h₁⟩
  have price := required_motion A B₀ B₁ op start
    ((stress_floor hm hf obs).trans_eq (subtract_balance A B₀ B₁ h₀ h₁))
  rw [norm_sub_rev] at c₀
  linarith only [price, slow, c₀, c₁, norm_sub_le_norm_sub_add_norm_sub B₁ P₁ B₀,
    norm_sub_le_norm_sub_add_norm_sub P₁ P₀ B₀]

/-- A robust design cannot use two static snapshots near a slowly evolving
preloaded kinetic field when the same realized history gives the four
pressure measurements. Other operating inputs and component choices are free. -/
theorem no_preloaded_robust_design {Device Θ Witness : Type*}
    (contracts : Bridge.DesignContracts Device Θ Witness) (spec : Device → Θ → Contract.PulseSpec)
    (kinetics : ∀ d θ, Witness → Contract.PulseKinetics (spec d θ).duration)
    (realizes : ∀ d θ, Witness → Contract.PulseHistory (spec d θ).duration → Prop)
    (design : Device) (U : Set Θ) {θ : Θ} (admissible : θ ∈ U)
    (A : E →L[ℝ] E) {μ f : ℝ} (op : ‖A‖ ≤ 1.000001) (hm : 1.25e-6 ≤ μ) (hf : 0.277 ≤ f)
    (B₀ B₁ : Witness → E) (g₀ g₁ : Witness → ℝ)
    (initial : ∀ w, contracts.equilibrium design θ w → 2 * μ * f * g₀ w + ⟪B₀ w, A (B₀ w)⟫ = 0)
    (final : ∀ w, contracts.equilibrium design θ w → 2 * μ * f * g₁ w + ⟪B₁ w, A (B₁ w)⟫ = 0)
    (P₀ P₁ : Contract.PulseHistory (spec design θ).duration → E)
    (measured : ∀ w h, realizes design θ w h → Contract.FinitePulsePerformance (spec design θ) h →
      ‖B₀ w‖ ≤ 5.2 ∧ ‖B₀ w - P₀ h‖ ≤ 0.0032 ∧ ‖B₁ w - P₁ h‖ ≤ 0.0032 ∧
      ‖P₁ h - P₀ h‖ ≤ 0.001 ∧ 112000 ≤ g₁ w - g₀ w) :
    ¬ Bridge.RobustDesign (contracts.withFinitePulse spec kinetics realizes) design U := by
  intro robust
  obtain ⟨w, h, eqn, _, real, _, met, _⟩ :=
    (Bridge.DesignContracts.robust_withFinitePulse_iff contracts spec kinetics realizes design U).mp
      robust θ admissible
  obtain ⟨start, c₀, c₁, slow, obs⟩ := measured w h real met
  exact no_snapshot_pair A (P₀ h) (P₁ h) op hm hf obs slow
    ⟨B₀ w, B₁ w, start, c₀, c₁, initial w eqn, final w eqn⟩

/-- The time-integrated weak Faraday measurement for a fixed spatial test.
The curl on the right applies to that test and has no time dependence. -/
theorem faraday_test [CompleteSpace E] (B electric : ℝ → E) (v curlV : E) {T : ℝ}
    (hT : 0 ≤ T) (hi : IntervalIntegrable electric volume 0 T)
    (law : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt (fun s => ⟪v, B s⟫) (-⟪curlV, electric t⟫) t) :
    ⟪v, B T - B 0⟫ = -⟪curlV, ∫ t in (0 : ℝ)..T, electric t⟫ := by
  have hc : IntervalIntegrable (fun t => ⟪curlV, electric t⟫) volume 0 T :=
    ⟨hi.1.const_inner _, hi.2.const_inner _⟩
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => ⟪v, B s⟫) (a := 0) (b := T)
    (fun t ht => law t (by rwa [uIcc_of_le hT] at ht)) hc.neg
  rw [inner_sub_right, ← ft, intervalIntegral.integral_neg]
  congr 1
  exact (innerSL ℝ curlV).intervalIntegral_comp_comm hi

/-- Polarizing the endpoint stress gives a single weak Faraday test. -/
theorem faraday_stress (A : E →L[ℝ] E) (B₀ B₁ impulse curlTest : E)
    (symm : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫)
    (faraday : ⟪A (B₀ + B₁), B₁ - B₀⟫ = -⟪curlTest, impulse⟫) :
    |⟪B₀, A B₀⟫ - ⟪B₁, A B₁⟫| ≤ ‖curlTest‖ * ‖impulse‖ := by
  have cross := (symm B₀ B₁).symm.trans (real_inner_comm _ _)
  rw [symm, map_sub, inner_add_left, inner_sub_right, inner_sub_right,
    cross] at faraday
  have eqn : ⟪B₀, A B₀⟫ - ⟪B₁, A B₁⟫ = ⟪curlTest, impulse⟫ := by linarith only [faraday]
  rw [eqn]
  exact abs_real_inner_le_norm _ _

/-- If only the initial field is smooth, unresolved final magnetic energy
still has to pay for stress not supplied by the tested electric impulse. -/
theorem rough_endpoint (A : E →L[ℝ] E) (B₀ b impulse curlInitial : E)
    (symm : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫)
    (faraday : ⟪A B₀, b⟫ = -⟪curlInitial, impulse⟫) :
    ⟪B₀, A B₀⟫ - ⟪B₀ + b, A (B₀ + b)⟫ ≤
      2 * (‖curlInitial‖ * ‖impulse‖) + ‖A‖ * ‖b‖ ^ 2 := by
  have cross := symm B₀ b
  have reverse := real_inner_comm (A B₀) b
  have bound := (abs_le.mp (abs_real_inner_le_norm curlInitial impulse)).2
  have self := (abs_le.mp (abs_real_inner_le_norm b (A b))).1
  have op := mul_le_mul_of_nonneg_left (A.le_opNorm b) (norm_nonneg b)
  rw [map_add, inner_add_left, inner_add_right, inner_add_right]
  linarith only [faraday, cross, reverse, bound, self, op]

/-- Quantitative coil/field requirements for this 1.5-second observation. -/
theorem electric_price {ℓ field curl : ℝ} (hℓ : 4e10 ≤ ℓ) (he : 0 ≤ field)
    (hc : curl ≤ 12000) (cost : 0.07756 * ℓ ≤ 1.5 * field * curl) :
    172000 < field ∧ (field ≤ 4.8e9 → ℓ < 1.12e15) := by
  have h := mul_le_mul_of_nonneg_left hc (show 0 ≤ 1.5 * field by positivity)
  constructor
  · linarith only [cost, h, hℓ]
  · intro cap
    linarith only [cost, h, cap]

/-- Price the curl of one smoothed stress test. Norms here are taken on the
physical support of the test with the original bore volume normalization. -/
theorem spatial_curl_price {scaledCurl field scaledGradient : ℝ}
    (hf : field ≤ 5.2) (hg : scaledGradient ≤ 20)
    (product : scaledCurl ≤ 1.42 * 1.000001 * (802 * field + scaledGradient)) :
    scaledCurl < 6000 := by linarith only [product, hf, hg]

/-- An electric-energy ceiling from the nonrest launch energy, possible
fusion mass defect and Poynting budget, all per original bore volume. -/
theorem electric_energy_limit {field uLaunch fuel ε : ℝ}
    (permit : 8.85e-12 ≤ ε) (launch : uLaunch ≤ 12e6) (available : fuel ≤ 3e19)
    (ledger : ε * field ^ 2 / 2 ≤ uLaunch + fuel * (17600 * 1.602176634e-16)) :
    field < 4.8e9 := by
  by_contra! high
  have hs := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 4.8e9) high
  have hp := mul_le_mul_of_nonneg_right permit (sq_nonneg field)
  linarith only [ledger, launch, available, hs, hp]

/-- The measured Faraday cost composed with actual magnetic stresses. The
electric ceiling below forces a finite upper length even with arbitrary coils
whenever both endpoint fields satisfy the displayed derivative measurement. -/
theorem limited_scale (A : E →L[ℝ] E) (B₀ B₁ impulse curlTest : E)
    {μ f g₀ g₁ ℓ : ℝ} (hm : 1.25e-6 ≤ μ) (hf : 0.277 ≤ f) (hℓ : 4e10 ≤ ℓ)
    (obs : 112000 ≤ g₁ - g₀)
    (h₀ : 2 * μ * f * g₀ + ⟪B₀, A B₀⟫ = 0) (h₁ : 2 * μ * f * g₁ + ⟪B₁, A B₁⟫ = 0)
    (symm : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫)
    (faraday : ⟪A (B₀ + B₁), B₁ - B₀⟫ = -⟪curlTest, impulse⟫)
    (test : ℓ * ‖curlTest‖ ≤ 12000) (drive : ‖impulse‖ ≤ 1.5 * 4.8e9) :
    ℓ < 1.12e15 := by
  have stress := (stress_floor hm hf obs).trans_eq (subtract_balance A B₀ B₁ h₀ h₁)
  have field := stress.trans ((le_abs_self _).trans (faraday_stress A B₀ B₁ impulse curlTest
    symm faraday))
  have hl : 0 ≤ ℓ := by linarith only [hℓ]
  have h := mul_le_mul_of_nonneg_left field hl
  have upper := mul_le_mul test drive (norm_nonneg impulse) (by norm_num)
  linarith only [h, upper]

/-- Without a derivative estimate for the final field: at the stated
macroscopic scale a 1 kV/m mean electric budget requires over 277 mT change. -/
theorem rough_motion_price {d : ℝ} (hd : 0 ≤ d)
    (cost : 0.07756 ≤ 2 * (6000 / 4e10) * (1.5 * 1000) + 1.000001 * d ^ 2) :
    0.277 < d := by
  by_contra! small
  linarith only [cost, mul_self_le_mul_self hd small]

end PlasmaLean.Design.ReactiveFieldSlew
