/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.DriftingThermalWall
public import PlasmaLean.Design.GyrophaseDensity
public import PlasmaLean.Theory.Contract.FinitePulse

/-! # Angular diffusion and the normal energy moment at a specular material -/

public section
noncomputable section
namespace PlasmaLean.Design.AngularDiffusionEdge

open MeasureTheory Set

abbrev electronCap : ℝ := 2 / (6.62607015e-34 : ℝ) ^ 3

/-- Twice the spherical generator applied to the square of the normal cosine.
The azimuthal term vanishes because the test depends only on that cosine. -/
theorem normal_square_generator (u : ℝ) :
    deriv (fun x : ℝ => (1 - x ^ 2) * (2 * x)) u / 2 = 1 - 3 * u ^ 2 := by
  have h := ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_pow 2 u)).mul
    ((hasDerivAt_id' u).const_mul 2)
  change deriv (((fun _ : ℝ => (1 : ℝ)) - (fun x : ℝ => x ^ 2)) * (fun x : ℝ => 2 * x)) u / 2 = _
  rw [h.deriv]
  simp only [Pi.sub_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

/-- A specular trace identifies the absolute first normal moment with twice
the one-way readout. The second normal moment is bounded by that readout. -/
theorem specular_moment {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (cost u : X → ℝ) (w : ∀ᵐ x ∂μ, 0 ≤ cost x ∧ |u x| ≤ 1)
    (sqInt : Integrable (fun x => cost x * u x ^ 2) μ)
    (absInt : Integrable (fun x => cost x * |u x|) μ) {Q : ℝ}
    (trace : ∫ x, cost x * |u x| ∂μ = 2 * Q) :
    (∫ x, cost x * u x ^ 2 ∂μ) ≤ 2 * Q := by
  rw [← trace]
  apply integral_mono_ae sqInt absInt
  filter_upwards [w] with x hx
  apply mul_le_mul_of_nonneg_left _ hx.1
  calc
    u x ^ 2 = |u x| * |u x| := by rw [← sq_abs]; ring
    _ ≤ |u x| := mul_le_of_le_one_right (abs_nonneg _) hx.2

/-- Filled electron balls in SI units. The threshold is momentum divided by
electron mass. The radial cost here is the FULL moment K|v|. -/
theorem fermi_trials :
    electronCap * (4 * (22 / 7) / 3) * (9.11e-31 * 11110) ^ 3 < 2.99e22 ∧
    9300 < 4 * 3.1415 * electronCap * (9.109e-31) ^ 4 * 11110 ^ 6 /
      (6 * 1.000001 * 2.000001) ∧
    electronCap * (4 * (22 / 7) / 3) * (9.11e-31 * 9585) ^ 3 < 1.92e22 ∧
    3830 < 4 * 3.1415 * electronCap * (9.109e-31) ^ 4 * 9585 ^ 6 /
      (6 * 1.000001 * 2.000001) := by norm_num [electronCap]

/-- The late nominal pressure and the two species' density-weighted raw
thermometers leave enough electrons below 10 keV, without choosing a shell. -/
theorem retained_number {t h n high : ℝ} (late : 1.4 ≤ t)
    (pressure : (2 / 3) * 5e19 * 1.602176634e-16 *
      (90 + 19.35 * t + 0.4 * t ^ 2) ≤ h)
    (thermometers : h ≤ 200 * 1.602176634e-19 * n)
    (hot : high ≤ 0.0152 * n) : 1.92e22 < n - high := by
  have sq := pow_le_pow_left₀ (by norm_num : 0 ≤ (1.4 : ℝ)) late 2
  linarith

/-- Low density forces a large electron pressure. Electrons slower than
20 km/s can carry under 4 Pa at this count. The remaining electrons pay
at least 30,000 m/s per unit pressure in the K|v| moment. -/
theorem whole_gate_cost {n h p M : ℝ} (tracking : 480652 ≤ h)
    (ionCold : h - p ≤ 100 * 1.602176634e-19 * n)
    (fullBall : 2.99e22 ≤ n → 9300 ≤ M)
    (fast : n < 2.99e22 → 30000 * (p - 4) ≤ M) : 9300 ≤ M := by
  by_cases dense : 2.99e22 ≤ n
  · exact fullBall dense
  · linarith only [fast (lt_of_not_ge dense), ionCold, tracking, lt_of_not_ge dense]

/-- The transport divergence integrated on a finite time window. Rates can
vary in time. The balance may equally be supplied by a regular weak trace. -/
theorem integrated_divergence {a b νmin Mmin cap initial terminal transfer : ℝ}
    (clock M Ψ : ℝ → ℝ) (ordered : a ≤ b)
    (finite : IntervalIntegrable (fun t => clock t * (M t - 3 * Ψ t)) volume a b)
    (floor : ∀ t ∈ Icc a b, νmin ≤ clock t ∧ Mmin ≤ M t ∧ Ψ t ≤ 2 * cap)
    (rate : 0 ≤ νmin) (surplus : 0 ≤ Mmin - 6 * cap)
    (start : 0 ≤ initial) (finish : terminal ≤ 2 * cap)
    (balance : terminal - initial + transfer =
      ∫ t in a..b, clock t * (M t - 3 * Ψ t)) :
    (b - a) * (νmin * (Mmin - 6 * cap)) - 2 * cap ≤ transfer := by
  have cmp := intervalIntegral.integral_mono_on (μ := volume) ordered
    (f := fun _ : ℝ => νmin * (Mmin - 6 * cap))
    (g := fun t : ℝ => clock t * (M t - 3 * Ψ t))
    (intervalIntegrable_const) finite (fun t ht => by
      obtain ⟨v, m, s⟩ := floor t ht
      exact mul_le_mul v (by linarith) surplus (rate.trans v))
  rw [intervalIntegral.integral_const, smul_eq_mul] at cmp
  linarith

theorem whole_gate_export {transfer : ℝ}
    (balance : (1.5 - 0) * (19700 * (9300 - 6 * 600)) - 2 * 600 ≤ transfer) :
    168433800 ≤ transfer := by linarith

theorem speed_dependent_export {transfer : ℝ}
    (balance : (1.5 - 1.4) * (100 * (3830 - 6 * 600)) - 2 * 600 ≤ transfer) :
    1100 ≤ transfer := by linarith

/-- A finite-pulse history with the measured normal-moment balance cannot
maintain its own wall cap when gas-side spatial export is insufficient. -/
theorem no_pulse_of_small_export {s : Contract.PulseSpec}
    {hist : Contract.PulseHistory s.duration} (duration : 1.5 ≤ s.duration)
    (wallCap : (s.wallFluxLimit : ℝ) ≤ 600)
    (clock M Ψ : ℝ → ℝ) {transfer : ℝ}
    (finite : IntervalIntegrable (fun t => clock t * (M t - 3 * Ψ t)) volume 0 1.5)
    (meas : ∀ t ∈ Icc (0 : ℝ) 1.5,
      19700 ≤ clock t ∧ 9300 ≤ M t ∧ Ψ t ≤ 2 * hist.wallHeatFlux t)
    (start : 0 ≤ Ψ 0)
    (balance : Ψ 1.5 - Ψ 0 + transfer = ∫ t in (0 : ℝ)..1.5, clock t * (M t - 3 * Ψ t))
    (small : transfer < 168433800) : ¬ Contract.FinitePulsePerformance s hist := by
  intro valid
  have readings (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1.5) :
      19700 ≤ clock t ∧ 9300 ≤ M t ∧ Ψ t ≤ 2 * 600 := by
    obtain ⟨freq, cost, compare⟩ := meas t ht
    have peak := (valid.maintained.2.wall t ⟨ht.1, ht.2.trans duration⟩).2.2.trans wallCap
    exact ⟨freq, cost, by linarith⟩
  have stop := (readings 1.5 ⟨by norm_num, le_rfl⟩).2.2
  have bound := integrated_divergence clock M Ψ (by norm_num : (0 : ℝ) ≤ 1.5)
    finite readings (by norm_num) (by norm_num) start stop balance
  linarith only [whole_gate_export bound, small]


/-- In a radial spin-limited fill with 90 percent occupation the angular
cosine gives one quarter of the full K|v| moment. The relativistic incidence
is bounded above by the quadratic-kinematics value in this certificate. -/
theorem cold_electron_readout {mass : ℝ} (hm : 9.109e-31 ≤ mass) :
    3 * (1e22 : ℝ) ^ 2 / (64 * Real.pi * (0.9 * electronCap) * mass ^ 2) < 291 := by
  have hm0 : 0 < mass := by linarith
  have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9.109e-31) hm 2
  have prod := mul_le_mul Real.pi_gt_d6.le h2 (sq_nonneg _) Real.pi_pos.le
  apply (div_lt_iff₀ (by dsimp [electronCap]; positivity)).mpr
  dsimp [electronCap]
  nlinarith only [prod]

/-- The scalar pressure weight divided by particle kinetic energy is
(1 + Erest/(Erest + K))/3. Compact energy mixing can raise the pressure
past the entire target gate at the ACQUIRED conserved kinetic energy. -/
theorem compressed_ion_capacity {energy barK rest pInit pElectron pMax : ℝ}
    (restPos : 0 < rest) (warm : 0 ≤ barK) (scale : barK ≤ 0.000001 * rest)
    (initial : 480652 ≤ pInit) (cold : pElectron ≤ 1)
    (energyFloor : (3 * 1000 / 1001) * (pInit - pElectron - 1) ≤ energy)
    (maximum : 3 * pMax * (rest + barK) = energy * (2 * rest + barK)) :
    959000 < pMax := by
  have en : 1440000 < energy := by linarith
  by_contra! bad
  have upper := mul_le_mul_of_nonneg_right bad (show 0 ≤ rest + barK by linarith)
  have lower := mul_le_mul_of_nonneg_right en.le (show 0 ≤ 2 * rest + barK by linarith)
  nlinarith only [upper, lower, maximum, scale, restPos]

end PlasmaLean.Design.AngularDiffusionEdge
