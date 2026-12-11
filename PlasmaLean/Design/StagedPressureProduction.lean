/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.InitialPressureSplit

/-! # Fuel staging with uniform initial pressure production

The quench first exchanges thermal tritons for thermal deuterons. An electron
reservoir of equal count and pressure adjusts the common matched energy.
The fuel-free band and the restoration of cold tritons use positive scalar
relaxation rates. The wall estimates use the optical depth of that relaxation. -/

public section
noncomputable section
namespace PlasmaLean.Design.StagedPressureProduction

open MeasureTheory Set Contract

/-- Bilinearity of the full accepted parent integral makes the fuel quench
quadratic even with a nonconstant event pressure increment. -/
theorem quench_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (s : ℝ) (event d t : X → ℝ) :
    (∫ x, event x * ((1 + s) * d x) * ((1 - s) * t x) ∂μ) =
      (1 - s ^ 2) * ∫ x, event x * d x * t x ∂μ := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun _ => by ring

/-- The Jüttner energy correction throughout the first-stage temperature
range. All masses and temperatures are in keV. -/
theorem thermal_factor {u θ m : ℝ} (mass : 510 ≤ m) (positive : 0 ≤ θ)
    (warm : θ ≤ 16) (bound : u ≤ 1.5 * θ + 15 * θ ^ 2 / (8 * m - 6 * θ)) :
    u ≤ 1.561 * θ := by
  have den : 0 < 8 * m - 6 * θ := by linarith
  have h : 15 * θ ≤ 0.061 * (8 * m - 6 * θ) := by linarith
  have d : 15 * θ ^ 2 / (8 * m - 6 * θ) ≤ 0.061 * θ := by
    apply (div_le_iff₀ den).mpr
    nlinarith only [mul_le_mul_of_nonneg_right h positive]
  linarith

/-- Interpolating only the electrons realizes the prescribed target energy
exactly, with a positive reserve at the richest admissible state. -/
theorem electron_mixing {p base target extra : ℝ} (pressure : 0 < p)
    (baseline : 1.5 * p ≤ base) (order : base ≤ target)
    (ceiling : target ≤ 1.561 * (16 / 15) * p) (room : 0.65 * p ≤ extra) :
    (target - base) / extra ∈ Icc (0 : ℝ) 0.26 ∧
    base + (target - base) / extra * extra = target := by
  have pos : 0 < extra := by linarith
  constructor
  · exact ⟨div_nonneg (sub_nonneg.mpr order) pos.le,
      (div_le_iff₀ pos).mpr (by linarith)⟩
  · field_simp
    ring

/-- The same relaxation frequency works along the complete hot-ion quench,
including the initially all-thermal endpoint. -/
theorem quench_pressure (hot s p : ℝ) (pressure : 0 < p) :
    (1 - s ^ 2) * hot + (15 * hot / p) * ((p / 15) * s ^ 2) = hot := by
  field_simp
  ring

/-- A linear blend in a fuel-free band retains an energy gap from the
local thermal state of the original pressure, even with changing density. -/
theorem fuel_free_energy {p a b thermal z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1)
    (left : 1.6 * p ≤ a) (right : 1.6 * p ≤ b) (eqEnergy : thermal ≤ 1.561 * p) :
    0.039 * p ≤ ((1 - z) * a + z * b) - thermal := by
  have h₁ := mul_le_mul_of_nonneg_left left (sub_nonneg.mpr hz.2)
  have h₂ := mul_le_mul_of_nonneg_left right hz.1
  linarith

/-- A strictly positive gain excess fixes a unique positive scalar
relaxation rate for a specified missing pressure source. -/
theorem repair_rate {missing gain : ℝ} (source : 0 < missing) (energetic : 0 < gain) :
    0 < missing / gain ∧ ∀ ν : ℝ, ν * gain = missing ↔ ν = missing / gain := by
  constructor
  · exact div_pos source energetic
  · intro ν
    exact (eq_div_iff energetic.ne').symm

/-- Core scalar pressure production uses the lower actual reaction rate
and conditional mean net half-trace of the retained alpha and lost fuels. -/
theorem hot_source_floor {events yield slope : ℝ} (rate : 0.0105 ≤ events)
    (deposition : 3420 - 6.1 - 400 ≤ yield)
    (physical : (2 / 3) * 5e19 * 1.602176634e-16 * (events * yield) ≤ slope) :
    169008 < slope := by
  have h := mul_le_mul rate deposition (by norm_num : (0 : ℝ) ≤ 3420 - 6.1 - 400)
    (by linarith : 0 ≤ events)
  linarith

/-- Retaining the N-379 material population determines a relaxation rate
in a bounded interval, independently of the large shell momentum. -/
theorem wall_frequency {hot gain ν : ℝ} (hotLow : 169008 < hot)
    (hotHigh : hot < 315102) (gainLow : 479050 < gain) (gainHigh : gain ≤ 480652.9902)
    (rate : 0 ≤ ν) (matched : ν * gain = hot) : 0.35 < ν ∧ ν < 0.658 := by
  constructor
  · have h := mul_le_mul_of_nonneg_left gainHigh rate
    linarith
  · have h := mul_le_mul_of_nonneg_left gainLow.le rate
    linarith

/-- The permitted optical depth in the reacting material layer.
The bound applies to time-dependent collar rates when the trace comparison holds. -/
theorem optical_budget {depth q : ℝ} (pos : 0 ≤ depth) (wall : q ≤ 600)
    (flux : 7.8e11 * (1 - Real.exp (-depth)) - 50 ≤ q) :
    depth < 8.334e-10 := by
  have f := CollisionalWallRefill.refill_fraction pos
  have step : depth / (1 + depth) ≤ 650 / 7.8e11 := by linarith
  have h := (div_le_iff₀ (by linarith : 0 < 1 + depth)).mp step
  linarith

/-- The lower calibrated collar rate regenerates more than the material
power allowance on every regular trace from 2.5 ns onward. -/
theorem staged_refill {t ν q : ℝ} (age : 2.5e-9 ≤ t) (frequency : 0.35 ≤ ν)
    (flux : 7.8e11 * (1 - Real.exp (-(ν * t))) - 50 ≤ q) : 632 < q := by
  have depth : 8.75e-10 ≤ ν * t := by
    linarith only [mul_le_mul frequency age (by norm_num : (0 : ℝ) ≤ 2.5e-9)
      (by linarith : 0 ≤ ν)]
  have f := CollisionalWallRefill.refill_fraction (a := 8.75e-10) (by norm_num)
  have e := Real.exp_le_exp.mpr (neg_le_neg depth)
  linarith

/-- One offending regular measurement excludes the specified operating
pulse in the native finite-pulse performance contract. -/
theorem no_staged_pulse {V : NNReal} {history : PulseHistory 1.5} {t ν q : ℝ}
    (age : 2.5e-9 ≤ t) (gate : t ≤ 1.5) (frequency : 0.35 ≤ ν)
    (flux : 7.8e11 * (1 - Real.exp (-(ν * t))) - 50 ≤ q)
    (observed : q ≤ history.wallHeatFlux t) :
    ¬ FinitePulsePerformance (ProtectedPulsePerformance.operatingPoint V) history := by
  intro fits
  have h := ((fits.maintained.2.wall t ⟨by linarith, gate⟩).2).2
  change history.wallHeatFlux t ≤ 600 at h
  linarith only [staged_refill age frequency flux, observed, h]

/-- The kernel ceiling bounds each of the two hot-parent loss frequencies
by 0.09 per second. Weighting by the positive event pressure gives the
rate derivative remaining when both initial BGK fuel sources vanish. -/
theorem reaction_derivative {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (w d t : X → ℝ) (pressure : Integrable w μ)
    (loss : Integrable (fun x => (d x + t x) * w x) μ)
    (positive : ∀ᵐ x ∂μ, 0 ≤ w x) (deuteron : ∀ᵐ x ∂μ, d x ≤ 0.09)
    (triton : ∀ᵐ x ∂μ, t x ≤ 0.09) :
    -0.18 * (∫ x, w x ∂μ) ≤ -(∫ x, (d x + t x) * w x ∂μ) := by
  have bound := integral_mono_ae loss (pressure.const_mul 0.18) (show
      ∀ᵐ x ∂μ, (d x + t x) * w x ≤ 0.18 * w x by
    filter_upwards [positive, deuteron, triton] with x h hd ht
    exact mul_le_mul_of_nonneg_right (by linarith) h)
  rw [integral_const_mul] at bound
  linarith

/-- The nominal core rate is one inverse second. With the calibrated quench
rate on a homogeneous D/e box, the two pressures have distinct accelerations,
despite agreeing in value and first derivative. -/
theorem staged_curvature {s ν target run hot cold : ℝ} (source : 169008 < s)
    (frequency : ν = 15 * s / 480652.9902) (matched : -0.008 * s ≤ target)
    (reaction : -0.18 * s ≤ run) (core : hot = target - s + run)
    (box : cold = -(ν * s)) : 676000 < hot - cold := by
  have rapid : 5.25 < ν := by
    rw [frequency]
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 480652.9902)).mpr
    linarith only [source]
  have cross := mul_lt_mul_of_pos_right rapid (by linarith : 0 < s)
  linarith

open Filter
open scoped Topology

/-- Right second-order limits suffice to test a family of maintained static
equilibria. The pressure increment has its equal linear terms canceled and
the tested magnetic stress has zero initial acceleration. -/
theorem two_probe_gap (pressure magnetic : ℝ → ℝ) {accel : ℝ}
    (kinetic : Tendsto (fun t => pressure t / t ^ 2) (𝓝[>] 0) (𝓝 (accel / 2)))
    (field : Tendsto (fun t => magnetic t / t ^ 2) (𝓝[>] 0) (𝓝 0))
    (gap : 676000 < accel) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 338000 * t ^ 2 < pressure t + magnetic t := by
  have lim := kinetic.add field
  have h : (338000 : ℝ) < accel / 2 + 0 := by linarith
  filter_upwards [lim (Ioi_mem_nhds h), self_mem_nhdsWithin] with t ht hp
  have pos : 0 < t := hp
  change 338000 < pressure t / t ^ 2 + magnetic t / t ^ 2 at ht
  rw [← add_div] at ht
  exact (lt_div_iff₀ (pow_pos pos 2)).mp ht


end PlasmaLean.Design.StagedPressureProduction
