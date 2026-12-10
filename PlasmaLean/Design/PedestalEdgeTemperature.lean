module

public import PlasmaLean.Design.JuttnerPedestal
public import PlasmaLean.Theory.Contract.FinitePulse
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic

/-!
# Species edge temperature on the diffuse magnetic pedestal

Temperatures are the lab-frame pressure trace divided by three times the
species density, in keV. The cold population has the same composition as the
hot asymptote. Incidence counts all incoming kinetic energy at a specular wall.
-/
public section
noncomputable section
namespace PlasmaLean.Design.PedestalEdgeTemperature
open Real MeasureTheory Contract Set Filter
open scoped Topology

/-- Two perpendicular momentum fibres have the full hot pressure
temperature, independently of how small the density becomes. -/
theorem bare_temperature {n p₃ T : ℝ} (positive : 0 < n) (third : 0 ≤ p₃)
    (trace : 3 * n * T = 15 * n + 15 * n + p₃) : 10 ≤ T := by
  by_contra! h
  nlinarith only [trace, third, mul_pos positive (sub_pos.mpr h)]

/-- A wall readout of the bare planar equilibrium rules out the native
finite-pulse operating contract for any selected species with a cooler cap. -/
theorem bare_not_performance {s : PulseSpec} {h : PulseHistory s.duration}
    {i : PulseSpecies} {t n p₃ : ℝ} (positive : 0 < n) (third : 0 ≤ p₃)
    (time : t ∈ Icc 0 s.duration) (cap : (s.edgeLimit i : ℝ) < 10)
    (trace : 3 * n * ((h.volume 1).species i).temperature t = 15 * n + 15 * n + p₃) :
    ¬ FinitePulsePerformance s h := by
  intro good
  exact (not_lt_of_ge (le_trans (bare_temperature positive third trace)
    (good.maintained.2.edge t time i))) cap

/-- Uniform isotropic neutral background changes both absolute normal
pressures equally and preserves the magnetic equilibrium's pressure jump. -/
theorem common_background (hot cold outer inner : ℝ)
    (balance : hot + inner = outer) : (hot + cold) + inner = cold + outer := by linarith

/-- The pressure-trace integrand of an on-shell particle is at most twice
its kinetic energy in the frame in which the wall is at rest. -/
theorem trace_le_twice_kinetic {K M q : ℝ} (positive : 0 < M) (kinetic : 0 ≤ K)
    (shell : q * (M + K) = K * (2 * M + K)) : q ≤ 2 * K := by
  apply le_of_mul_le_mul_right (a := M + K) _ (by positivity)
  nlinarith only [shell, sq_nonneg K]

/-- Per-species mixed edge temperature. The tail energy is in units of
hot density times hot temperature, and both densities use hot density units. -/
theorem mixed_temperature {η C hotEnergy T : ℝ} (bg : 0 < η) (density : 0 ≤ C)
    (nonnegative : 0 ≤ T) (tail : hotEnergy < 1e-13)
    (trace : 3 * (C + η) * T ≤ 2 * 15 * hotEnergy + 3 * 0.001 * η) :
    T < 0.001 + 1e-12 / η := by
  have h : (T - 0.001) * η < 1e-12 := by
    nlinarith only [trace, tail, mul_nonneg density nonnegative]
  linarith only [(lt_div_iff₀ bg).mpr h]

/-- For the nominal mixture every occupied species has pressure
temperature below 0.011 keV at the finite wall. -/
theorem nominal_temperature {C E T : ℝ} (density : 0 ≤ C) (nonnegative : 0 ≤ T)
    (tail : E < 1e-13) (trace : 3 * (C + 1e-10) * T ≤ 2 * 15 * E + 3 * 0.001 * 1e-10) :
    T < 0.011 := by
  have h := mixed_temperature (by norm_num : (0 : ℝ) < 1e-10) density nonnegative tail trace
  linarith only [h]

/-- Exact numerator of the normalized relativistic radial moment of
kinetic energy times speed, after removing the factor sqrt(2 tau). -/
theorem flux_moment (τ : ℝ) :
    (∫ x in Ioi (0 : ℝ), exp (-x) * x ^ 2 + (τ / 2) * (exp (-x) * x ^ 3)) =
    2 + 3 * τ := by
  have int (n : ℕ) : IntegrableOn (fun x : ℝ => exp (-x) * x ^ n) (Ioi 0) := by
    simpa only [add_sub_cancel_right, rpow_natCast] using
      (Real.GammaIntegral_convergent (show 0 < (n : ℝ) + 1 by positivity))
  have val (n : ℕ) : (∫ x in Ioi (0 : ℝ), exp (-x) * x ^ n) = n.factorial := by
    rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_eq_integral (by positivity)]
    simp only [add_sub_cancel_right, rpow_natCast]
  rw [integral_add (int 2) ((int 3).const_mul _), integral_const_mul, val 2, val 3]
  norm_num [Nat.factorial]
  ring

/-- The full radial energy law gives mean K times speed over c times cold
temperature below 0.0046, uniformly down to electron rest energy. -/
theorem normalized_cold_flux {τ Z : ℝ} (nonnegative : 0 ≤ τ) (mass : τ ≤ 2e-6)
    (normalization : 0.88 ≤ Z) :
    Real.sqrt (2 * τ) * (2 + 3 * τ) / Z < 0.0046 := by
  have root : Real.sqrt (2 * τ) ≤ 0.002 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  apply (div_lt_iff₀ (show 0 < Z by linarith)).mpr
  have h : Real.sqrt (2 * τ) * (2 + 3 * τ) ≤ 0.002 * (2 + 3 * 2e-6) := by gcongr
  linarith

/-- Nominal three-species background at one eV. The quarter comes from the
hemisphere cosine integral of the isotropic velocity direction. -/
theorem nominal_cold_incidence {cold : ℝ}
    (wall : cold ≤ (5e9 + 5e9 + 1e10) * (0.001 * 1.602176634e-16) *
      3e8 * 0.0046 / 4) : cold < 0.0012 := by linarith

/-- Joint gas and material readouts are feasible over this whole interval
of cold fractions for a specular insulated wall. Each flux input is gross. -/
theorem operating_range {η T hot cold : ℝ} (supply : 2e-11 ≤ η) (ceiling : η ≤ 5e-5)
    (gas : T < 0.001 + 1e-12 / η) (hotWall : hot < 15)
    (coldWall : cold ≤ η * 2e20 * (0.001 * 1.602176634e-16) * 3e8 * 0.0046 / 4) :
    T < 0.1 ∧ hot + cold < 600 := by
  have h : 1e-12 / η ≤ 0.05 := (div_le_iff₀ (by linarith : 0 < η)).mpr (by linarith)
  constructor <;> linarith

/-- The added pressure, in pascals, and the material readout in the ideal
specular, insulated preparation with uniform initial temperature 300 K. -/
theorem nominal_pressure_and_wall :
    (2e20 * 1e-10 * 0.001 * 1.602176634e-16 : ℝ) = 3.204353268e-9 ∧
    (300 : ℝ) ∈ Icc 0 305 := by norm_num

/-- A tiny change in hot temperature and hot density keeps each hot
partial pressure fixed and gives the mixed hot asymptote slack at both
the density and temperature floors. Density is relative to the old value. -/
theorem retuned_hot_asymptote {η : ℝ} (pos : 0 < η) :
    let θ := 15 + (15 - 0.0005) * η
    15 / θ * θ = 15 ∧ 1 < (1 + η) * (15 / θ) ∧
    15 < (θ + 0.001 * η) / (1 + η) := by
  dsimp only
  have hθ : 0 < 15 + (15 - 0.0005) * η := by linarith
  refine ⟨div_mul_cancel₀ _ hθ.ne', ?_, ?_⟩
  · rw [← mul_div_assoc, lt_div_iff₀ hθ]
    linarith
  · apply (lt_div_iff₀ (by linarith : 0 < 1 + η)).mpr
    linarith

/-- Strict asymptotic margins and convergence give simultaneous density
and temperature floors on an entire finite-position inner half-slab. -/
theorem finite_core {density temp : ℝ → ℝ} {d t : ℝ} (hd : 1 < d) (ht : 15 < t)
    (dn : Tendsto density atBot (𝓝 d)) (tn : Tendsto temp atBot (𝓝 t)) :
    ∃ x₀ : ℝ, ∀ x ≤ x₀, 1 < density x ∧ 15 < temp x :=
  eventually_atBot.mp ((dn.eventually_const_lt hd).and (tn.eventually_const_lt ht))

/-- Retuned rigidities at the full fifty-temperature cutoff. Energies are
in keV, and the three rest-energy and rigidity bounds are in D,T,e order. -/
theorem retuned_rigidity_margins :
    let θ : ℝ := 15 + (15 - 0.0005) * 1e-10
    50 * θ < 750.001 ∧ θ / 510 < 0.03 ∧
    (1e6 * 750.001 * (750.001 + 2 * 1877000) : ℝ) < (2.99e8 * 0.18) ^ 2 ∧
    (1e6 * 750.001 * (750.001 + 2 * 2810000) : ℝ) < (2.99e8 * 0.22) ^ 2 ∧
    (1e6 * 750.001 * (750.001 + 2 * 512) : ℝ) < (2.99e8 * 0.004) ^ 2 := by norm_num

/-- With the pressure-preserving hot temperature adjustment, the same
small cold fraction keeps the finite edge below 0.0111 keV. -/
theorem retuned_edge {C E T : ℝ} (density : 0 ≤ C) (nonnegative : 0 ≤ T)
    (tail : E < 1e-13)
    (trace : 3 * (C + 1e-10) * T ≤ 2 * (15 + (15 - 0.0005) * 1e-10) * E +
      3 * 0.001 * 1e-10) : T < 0.0111 := by
  nlinarith only [trace, tail, mul_nonneg density nonnegative]

end PlasmaLean.Design.PedestalEdgeTemperature
