/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CollisionalWallRefill
public import PlasmaLean.Design.HarmonicPulseWallExclusion
import all PlasmaLean.Design.HarmonicPulseWallExclusion
import all PlasmaLean.Design.FermionWallPressure

/-!
# Thermal refill of bounded electron gyro-orbits

N-365 bounds a common BGK target throughout a continuum of densities and
temperatures. The following shell and optical-age estimates use actual
wall-crossing phase volume and allow a small boost penalty.
-/

public section
noncomputable section
namespace PlasmaLean.Design.MagnetizedWallRefill
open Set MeasureTheory Contract

/-- Outward bounds for the N-292 electron-occupation trial. -/
theorem packing_constants : HarmonicPulseWallExclusion.densitySlope < 1.22e20 ∧
    HarmonicPulseWallExclusion.densityIntercept < 4e25 := by
  norm_num [HarmonicPulseWallExclusion.densitySlope,
    HarmonicPulseWallExclusion.densityIntercept, FermionWallPressure.spinCap]

/-- The skin pressure, energy and density trials bound the matched
zero-drift temperature in eV as well as the product nθ. -/
theorem skin_moments {p n U θ : ℝ} (hot : 429000 ≤ p)
    (thermometer : p ≤ 2 * n * 100 * 1.602176634e-19)
    (pack : n ≤ 4e25 + 1.22e20 * p)
    (rawLower : 1.5 * p ≤ U) (rawUpper : U ≤ 3 * p)
    (targetLower : 3 * n * θ * 1.602176634e-19 ≤ U)
    (targetUpper : U ≤ 3.006 * n * θ * 1.602176634e-19) :
    1.33e22 ≤ n ∧ 0.0143 ≤ θ ∧ θ ≤ 200 ∧ 1.33e24 ≤ n * θ := by
  have density : 1.33e22 ≤ n := by linarith
  have pos : 0 < n := by linarith
  refine ⟨density, ?_, ?_, by linarith⟩
  · by_contra! low
    have h := mul_lt_mul_of_pos_left low pos
    linarith
  · by_contra! high
    have h := mul_lt_mul_of_pos_left high pos
    linarith

/-- A bounded drift changes the upper energy matching law by the stated
per-electron energy debit, while preserving the inputs of the shell lemma. -/
theorem drifting_skin_moments {p n U θ : ℝ} (hot : 429000 ≤ p)
    (thermometer : p ≤ 2 * n * 100 * 1.602176634e-19)
    (pack : n ≤ 4e25 + 1.22e20 * p)
    (rawLower : 1.5 * p ≤ U) (rawUpper : U ≤ 3 * p)
    (targetLower : 3 * n * θ * 1.602176634e-19 ≤ U)
    (targetUpper : U ≤ (3.007 * n * θ + 0.000079 * n) * 1.602176634e-19) :
    1.33e22 ≤ n ∧ 0.0143 ≤ θ ∧ θ ≤ 200 ∧ 1.33e24 ≤ n * θ := by
  have density : 1.33e22 ≤ n := by linarith
  have pos : 0 < n := by linarith
  refine ⟨density, ?_, ?_, by linarith⟩
  · by_contra! low
    have h := mul_lt_mul_of_pos_left low pos
    linarith
  · by_contra! high
    have h := mul_lt_mul_of_pos_left high pos
    linarith

/-- Conservative tilt comparison including lab-number normalization.
The exponent debit is measured in units of the proper temperature. -/
theorem drift_tilt {γ debit : ℝ} (pos : 0 < γ) (slow : γ ≤ 1.000001)
    (loss : debit ≤ 0.008) : 0.99 < Real.exp (-debit) / γ := by
  apply (lt_div_iff₀ pos).mpr
  linarith [Real.add_one_le_exp (-debit)]

/-- Inverse-temperature profile squared, with either of the two lower
number envelopes. The turnover occurs at y = (k+1)/0.64. -/
def profile (k : ℕ) (y : ℝ) := y ^ (k + 1) * Real.exp (-(0.64 * y))

theorem profile_derivative (k : ℕ) (y : ℝ) :
    HasDerivAt (profile k)
      (y ^ k * Real.exp (-(0.64 * y)) * ((k + 1 : ℕ) - 0.64 * y)) y := by
  have h := (hasDerivAt_pow (k + 1) y).mul (((hasDerivAt_id' y).const_mul 0.64).neg.exp)
  convert h using 1
  · rfl
  · simp [pow_succ]
    ring

private theorem profile_increases (k : ℕ) {a b : ℝ} (ha : 0 ≤ a)
    (turn : 0.64 * b ≤ (k + 1 : ℕ)) : MonotoneOn (profile k) (Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun y _ => (profile_derivative k y).continuousAt.continuousWithinAt)
    (fun y _ => (profile_derivative k y).differentiableAt.differentiableWithinAt)
  intro y hy
  rw [interior_Icc] at hy
  rw [(profile_derivative k y).deriv]
  have hpos : 0 ≤ y := le_trans ha hy.1.le
  exact mul_nonneg (by positivity) (by linarith [hy.2])

private theorem profile_decreases (k : ℕ) {a b : ℝ} (ha : 0 ≤ a)
    (turn : (k + 1 : ℕ) ≤ 0.64 * a) : AntitoneOn (profile k) (Icc a b) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun y _ => (profile_derivative k y).continuousAt.continuousWithinAt)
    (fun y _ => (profile_derivative k y).differentiableAt.differentiableWithinAt)
  intro y hy
  rw [interior_Icc] at hy
  rw [(profile_derivative k y).deriv]
  have hpos : 0 ≤ y := le_trans ha hy.1.le
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hy.1])

/-- A global lower bound at cold temperatures. Only the two endpoints
need numerical evaluation, including the difficult 1/70 eV endpoint. -/
theorem cold_profile {y : ℝ} (hy : 1 ≤ y) (hmax : y ≤ 70) :
    1 < 10000 * 200 ^ 3 * profile 4 y := by
  have hleft : 1 < 10000 * 200 ^ 3 * profile 4 1 := by
    norm_num [profile]
    linarith [Real.add_one_le_exp (-(0.64 : ℝ))]
  have hright : 1 < 10000 * 200 ^ 3 * profile 4 70 := by
    have expBound : Real.exp (44.8 : ℝ) < 2.72 ^ 45 := by
      have h := pow_lt_pow_left₀ (by linarith only [Real.exp_one_lt_d9] : Real.exp 1 < 2.72)
        (Real.exp_pos _).le (by norm_num : (45 : ℕ) ≠ 0)
      rw [← Real.exp_natCast_mul] at h
      exact (Real.exp_lt_exp.mpr (by norm_num : (44.8 : ℝ) < (45 : ℕ) * 1)).trans h
    norm_num [profile, Real.exp_neg] at *
    field_simp
    linarith
  by_cases h : y ≤ 125 / 16
  · have comp := profile_increases 4 (a := 1) (b := 125 / 16) (by norm_num) (by norm_num)
      (show (1 : ℝ) ∈ Icc 1 (125 / 16) by norm_num) ⟨hy, h⟩ hy
    linarith
  · have comp := profile_decreases 4 (a := 125 / 16) (b := 70) (by norm_num) (by norm_num)
      (show y ∈ Icc (125 / 16) 70 from ⟨(le_of_not_ge h), hmax⟩)
      (show (70 : ℝ) ∈ Icc (125 / 16) 70 by norm_num) hmax
    linarith

/-- The common shell gain relative to the unnormalized reference at
1.33e22 m⁻³, 200 eV. Here s=n/n₀, y=1/θ and E is in eV. -/
theorem shell_gain {s y E : ℝ} (density : 1 ≤ s) (pressure : 100 * y ≤ s)
    (hy : 1 / 200 ≤ y) (hmax : y ≤ 70) (shell : E ≤ 0.32) :
    0.998 ≤ s * Real.sqrt ((200 * y) ^ 3) * Real.exp (-(E * y)) := by
  have pos : 0 < y := by linarith
  have sp : 0 ≤ s := by linarith
  suffices h : 0.998 ≤ s * Real.sqrt ((200 * y) ^ 3) * Real.exp (-(0.32 * y)) by
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right shell pos.le])
  apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul]
  have reduce : (2 : ℕ) * -(0.32 * y) = -(0.64 * y) := by norm_num; ring
  rw [reduce, mul_pow]
  by_cases warm : y ≤ 1
  · have comp := profile_increases 2 (a := 1 / 200) (b := 1) (by norm_num) (by norm_num)
      (show (1/200 : ℝ) ∈ Icc (1/200) 1 by norm_num) ⟨hy, warm⟩ hy
    have low := Real.add_one_le_exp (-(0.0032 : ℝ))
    norm_num [profile] at comp
    have hs : 1 ≤ s ^ 2 := by nlinarith [sq_nonneg (s - 1)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs)
      (show 0 ≤ y ^ 3 * Real.exp (-(0.64 * y)) by positivity)]
  · have comp := cold_profile (le_of_not_ge warm) hmax
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 100 * y) pressure 2
    norm_num [profile] at comp
    nlinarith [mul_nonneg (sub_nonneg.mpr hs)
      (show 0 ≤ y ^ 3 * Real.exp (-(0.64 * y)) by positivity)]

/-- The kinetic-energy Jacobian bound on the Jüttner partition function
costs less than 0.3% across the entire temperature interval. -/
theorem normalized_gain {x gain : ℝ} (hx : 0 ≤ x) (small : x ≤ 0.0004)
    (compare : 0.998 / (1 + 15 * x / 8 + 15 * x ^ 2 / 16) ≤ gain) : 0.995 < gain := by
  have sq := (sq_le_sq₀ hx (by norm_num : 0 ≤ (0.0004 : ℝ))).mpr small
  have den : 0 < 1 + 15 * x / 8 + 15 * x ^ 2 / 16 := by positivity
  apply lt_of_lt_of_le _ compare
  apply (lt_div_iff₀ den).mpr
  linarith

/-- The physical number and temperature hypotheses imply the common shell
minorant after the complete Jüttner normalization. Energies are in eV. -/
theorem physical_minorant {n θ E x gain : ℝ}
    (density : 1.33e22 ≤ n) (pressure : 1.33e24 ≤ n * θ)
    (lo : 0.0143 ≤ θ) (hi : θ ≤ 200) (shell : E ≤ 0.32)
    (hx : 0 ≤ x) (hsmall : x ≤ 0.0004)
    (norm : n / 1.33e22 * Real.sqrt ((200 * (1 / θ)) ^ 3) * Real.exp (-(E * (1 / θ))) /
      (1 + 15 * x / 8 + 15 * x ^ 2 / 16) ≤ gain) : 0.995 < gain := by
  have positive : 0 < θ := by linarith
  have s := shell_gain (s := n / 1.33e22) (y := 1 / θ) (E := E)
    (by apply (le_div_iff₀ (by norm_num)).mpr; linarith)
    (by apply (le_div_iff₀ (by norm_num)).mpr; field_simp; linarith)
    (by apply (le_div_iff₀ positive).mpr; linarith)
    (by apply (div_le_iff₀ positive).mpr; linarith) shell
  apply normalized_gain hx hsmall
  exact (div_le_div_of_nonneg_right s (by positivity)).trans norm

/-- The exact relativistic crossing polynomial in kinetic energy is
at least the nonrelativistic polynomial used for the bolometric floor. -/
theorem energy_crossing (m K c : ℝ) (hK : 0 ≤ K) :
    2 * m * K ^ 2 ≤ K * (2 * m * K + K ^ 2 / c ^ 2) := by
  nlinarith [mul_nonneg hK (div_nonneg (sq_nonneg K) (sq_nonneg c))]

/-- Analytic primitive of the positive truncated crossing kernel. -/
theorem cubic_shell (k : ℝ) : (∫ u in (0 : ℝ)..k, u ^ 2) = k ^ 3 / 3 := by
  rw [integral_pow]
  norm_num

/-- Certified target fluxes in the two energy shells. The scalar d is
the momentum denominator sqrt(2π mₑ · 200 eV). -/
theorem radial_fluxes {m d qsmall qlarge : ℝ} (hm : m ≤ 9.11e-31) (hd : 0 < d)
    (scale : d ^ 2 = 2 * Real.pi * m * (200 * 1.602176634e-19))
    (small : 0.995 * 1.33e22 * (0.30 * 1.602176634e-19) ^ 3 /
      (3 * (200 * 1.602176634e-19) * d) ≤ qsmall)
    (large : 0.995 * 1.33e22 * (0.32 * 1.602176634e-19) ^ 3 /
      (3 * (200 * 1.602176634e-19) * d) ≤ qlarge) :
    1128 < qsmall ∧ 1368 < qlarge := by
  have upper : d < 1.355e-23 := by
    by_contra! h
    have hπ := mul_le_mul_of_nonneg_left hm Real.pi_pos.le
    have hmπ := mul_le_mul_of_nonneg_right Real.pi_lt_d6.le (by norm_num : 0 ≤ (9.11e-31 : ℝ))
    nlinarith [sq_nonneg (d - 1.355e-23), mul_nonneg (sub_nonneg.mpr h)
      (by linarith : 0 ≤ d + 1.355e-23)]
  constructor
  · apply lt_of_lt_of_le _ small
    apply (lt_div_iff₀ (by positivity)).mpr
    linarith
  · apply lt_of_lt_of_le _ large
    apply (lt_div_iff₀ (by positivity)).mpr
    linarith

/-- Radius at the actual 4.999 T guide floor for arbitrary pitch and
the exact relativistic momentum in either shell. -/
theorem shell_radii {K momentum B ρ : ℝ} (hK : 0 ≤ K) (hB : 4.999 ≤ B)
    (energy : momentum ^ 2 ≤ 2 * 9.11e-31 * K + K ^ 2 / 299792458 ^ 2)
    (radius : ρ ≤ momentum / (1.602176634e-19 * B)) :
    (K ≤ 0.30 * 1.602176634e-19 → ρ < 0.370e-6) ∧
    (K ≤ 0.32 * 1.602176634e-19 → ρ < 0.382e-6) := by
  have pos : 0 < 1.602176634e-19 * B := by linarith
  constructor <;> intro cap
  all_goals
    apply lt_of_le_of_lt radius
    apply (div_lt_iff₀ pos).mpr
    by_contra! fail
    have sq := pow_le_pow_left₀ hK cap 2
  · have pm : 0.370e-6 * 1.602176634e-19 * 4.999 ≤ momentum := by linarith
    have sqp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.370e-6 * 1.602176634e-19 * 4.999) pm 2
    nlinarith
  · have pm : 0.382e-6 * 1.602176634e-19 * 4.999 ≤ momentum := by linarith
    have sqp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.382e-6 * 1.602176634e-19 * 4.999) pm 2
    nlinarith
/-- Only one second of orbital control is used in the end and gate tests.
The 0.99 factor allows a bounded target drift. -/
theorem endpoint_refill {shell Q : ℝ} (gain : 1100 ≤ shell)
    (history : 0.99 * (1 - Real.exp (-1)) * shell ≤ Q) : 680 < Q := by
  have lit : Real.exp (-1) < 0.37 := by
    rw [Real.exp_neg, ← one_div]
    exact (div_lt_iff₀ (Real.exp_pos _)).mpr (by linarith only [Real.exp_one_gt_d9])
  nlinarith [mul_nonneg (sub_nonneg.mpr gain) (by linarith : 0 ≤ 1 - Real.exp (-1))]

/-- Average compact-orbit optical exposure grows to one second and
then stays at its certified one-second lower bound. -/
theorem gate_weight :
    ((∫ t in (0 : ℝ)..1, 1 - Real.exp (-t)) + 0.5 * (1 - Real.exp (-1))) / 1.5 =
      (1 + Real.exp (-1)) / 3 := by
  rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun t => Real.exp (-t))
    (continuous_const.intervalIntegrable _ _)
    ((Real.continuous_exp.comp continuous_neg).intervalIntegrable _ _),
    intervalIntegral.integral_const, CollisionalWallRefill.survival_integral]
  simp
  ring

theorem gate_refill {shell meanQ : ℝ} (gain : 1360 ≤ shell)
    (history : 0.99 * ((1 + Real.exp (-1)) / 3) * shell ≤ meanQ) : 610 < meanQ := by
  have lit : 0.365 < Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div]
    exact (lt_div_iff₀ (Real.exp_pos _)).mpr (by linarith only [Real.exp_one_lt_d9])
  nlinarith [mul_nonneg (sub_nonneg.mpr gain) (show 0 ≤ 1 + Real.exp (-1) by positivity)]

/-- Integrate a pointwise one-second optical-age lower bound through the
predeclared 1.5-second gate, allowing arbitrary earlier wall populations. -/
theorem gate_history (Q : ℝ → ℝ) {shell : ℝ} (gain : 1360 ≤ shell)
    (early : IntervalIntegrable Q volume 0 1) (late : IntervalIntegrable Q volume 1 1.5)
    (refill : ∀ t ∈ Icc (0 : ℝ) 1.5, 0.99 * shell * (1 - Real.exp (-min t 1)) ≤ Q t) :
    610 < (∫ t in (0 : ℝ)..1.5, Q t) / 1.5 := by
  have ic : IntervalIntegrable (fun t : ℝ => 1 - Real.exp (-t)) volume 0 1 :=
    (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).intervalIntegrable _ _
  have fa := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    (ic.const_mul (0.99 * shell)) early (fun t ht => by
      simpa only [min_eq_left ht.2] using (refill t ⟨ht.1, by linarith [ht.2]⟩))
  have fb := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (1 : ℝ) ≤ 1.5)
    (intervalIntegrable_const (c := 0.99 * shell * (1 - Real.exp (-1)))) late (fun t ht => by
      simpa only [min_eq_right ht.1] using (refill t ⟨by linarith [ht.1], ht.2⟩))
  rw [intervalIntegral.integral_const_mul] at fa
  rw [intervalIntegral.integral_const] at fb
  rw [← intervalIntegral.integral_add_adjacent_intervals early late]
  apply gate_refill gain
  have w := gate_weight
  rw [← w]
  norm_num at fb ⊢
  linarith

/-- A measured one-second crossing excludes the nominal operating
contract even if all other particle populations have zero incident energy. -/
theorem no_operating_pulse {V : NNReal} {history : PulseHistory 1.5} {shell Q : ℝ}
    (gain : 1100 ≤ shell) (transport : 0.99 * (1 - Real.exp (-1)) * shell ≤ Q)
    (readout : Q ≤ history.wallHeatFlux 1) :
    ¬ FinitePulsePerformance (ProtectedPulsePerformance.operatingPoint V) history := by
  intro met
  have ht : (1 : ℝ) ∈ Icc 0 1.5 := by norm_num
  have cap := ((met.maintained.2.wall 1 ht).2).2
  change history.wallHeatFlux 1 ≤ 600 at cap
  linarith only [endpoint_refill gain transport, readout, cap]

end PlasmaLean.Design.MagnetizedWallRefill
