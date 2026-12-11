/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.BufferEnergyDefect
import Mathlib.Tactic

/-! # Whole-device gain when a protected core burns in a pressure-bearing vessel

Counts below are divided by the initial pair count of the protected core.
One energy unit is one keV per such pair. Pressures appearing in the energy
ledger are multiplied by 3/2 and divided by the keV energy density of the
initial pairs. N-414 derives the core and boundary flux identifications.
-/

public section
noncomputable section
namespace PlasmaLean.Design.ExteriorBurnBudget

open Contract MeasureTheory

/-- The matched electron defect stays below 3.5 keV on the actual thermal range. -/
theorem electron_defect {θ m d : ℝ} (temp : θ ∈ Set.Icc 0 30.1) (mass : 510 ≤ m)
    (pos : 0 ≤ d) (thermal : d * (8 * m - 6 * θ) ≤ 15 * θ ^ 2) : d < 3.5 := by
  have den : 8 * 510 - 6 * 30.1 ≤ 8 * m - 6 * θ := by linarith [temp.2]
  have sq := sq_le_sq' (by linarith [temp.1] : -(30.1 : ℝ) ≤ θ) temp.2
  linarith only [mul_le_mul_of_nonneg_left den pos, thermal, sq]

/-- Dropping the surviving launch defect only after subtracting the launch ledger
keeps the pressure estimate coupled to the same burned fraction as the energy yield. -/
theorem core_pressure_per_pair {b U₀ U D₀ D fresh : ℝ} (burn : 0 ≤ b)
    (weight : fresh ≤ 0.8) (initial : U₀ - D₀ = 90)
    (charged : U₀ + 3020 * b ≤ U)
    (defect : D ≤ D₀ + (2 * 3.5 + 2.025 * 0.005) * fresh + 6.1 * b) :
    84 + 3013 * b ≤ U - D := by linarith

/-- Subtraction of the protected region's count balance from the device's count
balance leaves only exterior inventory, net input and births in the exterior. -/
theorem exterior_burn_from_inventory {start final supply outward births : ℝ}
    (stock : 0 ≤ final) (loss : 0 ≤ outward)
    (balance : final = start + supply - outward - births) :
    births ≤ start + supply := by linarith

/-- Subtract the measured change of charged kinetic energy in the protected
core before pricing the rest of the vessel. An orthogonal magnetic-energy excess
or an unrecovered output belongs on the nonnegative side of the device balance. -/
theorem exterior_budget {core₀ core₁ outer₀ outer₁ input paid fieldLoss
    nuclearCore nuclearOuter y spare : ℝ}
    (bill : core₀ + outer₀ + input ≤ paid)
    (whole : core₁ + outer₁ + fieldLoss ≤
      core₀ + outer₀ + input + nuclearCore + nuclearOuter + spare)
    (core : core₁ = core₀ + nuclearCore)
    (fields : 0 ≤ fieldLoss) (source : nuclearOuter ≤ 3562 * y) :
    core₀ + outer₁ ≤ paid + 3562 * y + spare := by linarith

/-- Any charged exterior particle measure costs at least its raw scalar pressure
times three halves, integrated over all species and positions in that exterior. -/
theorem exterior_energy_of_mean {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (rest gamma : X → ℝ) (hm : ∀ x, 0 ≤ rest x) (hg : ∀ x, 1 ≤ gamma x)
    (energy : Integrable (BufferEnergyDefect.shellEnergy rest gamma) μ)
    (pressure : Integrable (BufferEnergyDefect.shellPressure rest gamma) μ)
    {ratio outerMean : ℝ} (readout : ratio * outerMean =
      1.5 * ∫ x, BufferEnergyDefect.shellPressure rest gamma x ∂μ) :
    ratio * outerMean ≤ ∫ x, BufferEnergyDefect.shellEnergy rest gamma x ∂μ := by
  rw [readout]
  exact BufferEnergyDefect.mass_shell_energy_floor μ rest gamma hm hg energy pressure

/-- Necessary gain test, allowing both a signed exterior pressure deficit and
energy delivered from outside the billed particle and heating accounts. -/
theorem gain_price {b y ratio hot outer paid spare : ℝ} (volume : 0 ≤ ratio)
    (pressure : 84 + 3013 * b ≤ hot)
    (budget : 90 + ratio * outer ≤ paid + 3562 * y + spare)
    (gain : 1.69 * paid ≤ 17589 * (b + y)) :
    1.69 * (90 + ratio * (84 + 3013 * b)) - 17589 * b ≤
      (17589 + 1.69 * 3562) * y + 1.69 * (spare + ratio * (hot - outer)) := by
  linarith only [mul_le_mul_of_nonneg_left pressure volume, budget, gain]

/-- Matching a broad exterior to the hot pressure sets a positive minimum
amount of supplementary exterior burning at the 1.69 gain target. -/
theorem exterior_fuel_required {b y ratio hot outer paid : ℝ}
    (burn : b ∈ Set.Icc 0 (24942126161 / 1e12)) (volume : 1.27 ≤ ratio)
    (pressure : 84 + 3013 * b ≤ hot) (matched : hot ≤ outer)
    (budget : 90 + ratio * outer ≤ paid + 3562 * y)
    (gain : 1.69 * paid ≤ 17589 * (b + y)) : 0.00232 < y := by
  have pos : 0 ≤ 84 + 3013 * b := by linarith [burn.1]
  have floor := mul_le_mul volume (pressure.trans matched) pos (by linarith)
  linarith only [burn.2, floor, budget, gain]

/-- An upper gain for every duration through 1.5 seconds on the same preparation,
including a completely burning exterior tritium inventory of one part in a thousand. -/
theorem gain_ceiling {b y ratio outer paid : ℝ} (burn : b ∈ Set.Icc 0 (24942126161 / 1e12))
    (extra : y ≤ 0.001) (volume : 1.27 ≤ ratio) (press : 84 + 3013 * b ≤ outer)
    (budget : 90 + ratio * outer ≤ paid + 3562 * y) :
    17589 * (b + y) < 1.582 * paid := by
  have pos : 0 ≤ 84 + 3013 * b := by linarith [burn.1]
  have floor := mul_le_mul volume press pos (by linarith)
  linarith only [burn.2, floor, budget, extra]

/-- If a different equilibrium achieves the target from that fuel, it must
reduce the mean exterior scalar pressure below the hot reading. -/
theorem pressure_gap {b y ratio hot outer paid gapPa : ℝ}
    (burn : b ∈ Set.Icc 0 (24942126161 / 1e12)) (extra : y ≤ 0.001)
    (volume : 1.27 ≤ ratio) (nonnegative : 0 ≤ outer)
    (pressure : 84 + 3013 * b ≤ hot) (budget : 90 + ratio * outer ≤ paid + 3562 * y)
    (gain : 1.69 * paid ≤ 17589 * (b + y))
    (units : gapPa = (2 / 3 : ℝ) * 8010.88317 * (hot - outer)) : 78000 < gapPa := by
  linarith only [mul_le_mul_of_nonneg_right volume nonnegative, burn.2, extra, pressure,
    budget, gain, units]

/-- The scaled transverse current necessary to carry the pressure contrast when
every radial segment from the hot cut to the material is at most 0.342 minor radii. -/
theorem current_required {gap force current : ℝ} (pressure : 78000 < gap)
    (path : gap ≤ 0.342 * force) (mhd : force ≤ 5.2 * current) :
    43800 < current := by linarith

/-- A compensated pressure deficit or an additional energy source must pay the
same whole-device price if the exterior contains only the specified fuel. -/
theorem extra_energy_required {b y ratio paid work : ℝ}
    (burn : b ∈ Set.Icc 0 (24942126161 / 1e12)) (extra : y ≤ 0.001)
    (volume : 1.27 ≤ ratio)
    (budget : 90 + ratio * (84 + 3013 * b) ≤ paid + 3562 * y + work)
    (gain : 1.69 * paid ≤ 17589 * (b + y)) : 18.56 < work := by
  have pos : 0 ≤ 84 + 3013 * b := by linarith [burn.1]
  linarith only [mul_le_mul_of_nonneg_right volume pos, budget, gain, burn.2, extra]

/-- A nonnegative pressure on the full exterior also prices its flat-volume
annulus mean when the physical volume element is bounded below there. -/
theorem annulus_price {outerEnergy flatMean : ℝ} (pos : 0 ≤ flatMean)
    (density : (1 - (2 : ℝ) ^ (-44 : ℤ)) * (1.29 * flatMean) ≤ outerEnergy) :
    1.27 * flatMean ≤ outerEnergy := by
  have coeff : (1.27 : ℝ) ≤ (1 - (2 : ℝ) ^ (-44 : ℤ)) * 1.29 := by norm_num
  linarith only [mul_le_mul_of_nonneg_right coeff pos, density]

/-- The compact weak-stress test applies to fields with finite energy and
balanced sheets. Distance and reference RMS are taken in the same bore. -/
theorem static_field_distance {gap ratio μ reference distance : ℝ}
    (pressure : 78000 < gap) (bore : 0.435 ≤ ratio) (permeability : 1.25e-6 ≤ μ)
    (guide : reference ≤ 5.2) (pos : 0 ≤ distance)
    (stress : 2 * μ * (ratio * gap) ≤ 1.8 * ((2 * reference + distance) * distance)) :
    0.0045 < distance := by
  by_contra! small
  have geometric := mul_le_mul bore pressure.le (by norm_num) (by linarith)
  have lhs := mul_le_mul (show 2 * 1.25e-6 ≤ 2 * μ by linarith) geometric
    (by norm_num) (by linarith)
  have rhs := mul_le_mul (show 2 * reference + distance ≤ 2 * 5.2 + 0.0045 by linarith)
    small pos (by norm_num)
  linarith only [lhs, rhs, stress]

/-- Round inner and fuel-support tori give explicit bounds on the outer volume
and the maximum number of tritons in the transition. -/
theorem shaped_volumes :
    (1.29 : ℝ) * 0.6599 ^ 2 < 0.999 ^ 2 - 0.6599 ^ 2 ∧
    (0.6601 ^ 2 - 0.6599 ^ 2 : ℝ) < 0.00061 * 0.6599 ^ 2 := by norm_num

/-- The narrow fuel-support example has a still smaller whole-device gain. -/
theorem staged_gain_ceiling {b y ratio outer paid : ℝ}
    (burn : b ∈ Set.Icc 0 (24942126161 / 1e12)) (extra : y ≤ 0.00061)
    (volume : 1.29 ≤ ratio) (press : 84 + 3013 * b ≤ outer)
    (budget : 90 + ratio * outer ≤ paid + 3562 * y) :
    17589 * (b + y) < 1.534 * paid := by
  have pos : 0 ≤ 84 + 3013 * b := by linarith [burn.1]
  have floor := mul_le_mul volume press pos (by linarith)
  linarith only [burn.2, floor, budget, extra]

/-- A wider hot plateau pays for the full pressure-loaded exterior at ignition.
All energies use the same reference volume, including transition and auxiliary
heat. The lower nuclear yield counts only births in the protected 0.95 core. -/
theorem wide_core_endpoint {yield hot transition outer aux : ℝ}
    (births : 17500 * 0.0121 * 0.95 ^ 2 ≤ yield)
    (startup : hot ≤ 91.7 * 0.96 ^ 2)
    (interface : transition ≤ 180 * (0.98 ^ 2 - 0.96 ^ 2))
    (edge : outer ≤ 180 * (1.00034 ^ 2 - 0.98 ^ 2)) :
    1.935 * (hot + transition + outer) < yield ∧
    (aux ≤ 14.33 → 1.69 * (hot + transition + outer + aux) < yield) := by
  constructor
  · linarith only [births, startup, interface, edge]
  · intro heating
    linarith only [births, startup, interface, edge, heating]

/-- The wider core can pay for its startup, but directly continuing its tracking
buffer to the measured edge violates the separate D/e temperature requirement. -/
theorem no_pulse_of_tracking_edge {s : PulseSpec} {h : PulseHistory s.duration}
    {t p : ℝ} (time : t ∈ Set.Icc 0 s.duration)
    (hot : 637000 ≤ p) (limitD : (s.edgeLimit .deuterium : ℝ) ≤ 0.1)
    (limitE : (s.edgeLimit .electron : ℝ) ≤ 0.1)
    (edge : p = (1.505e22 * 1.602176634e-16) *
      (((h.volume 1).species .deuterium).temperature t +
       ((h.volume 1).species .electron).temperature t)) :
    ¬ FinitePulsePerformance s h := by
  intro met
  have d := (met.maintained.2.edge t time .deuterium).trans limitD
  have e := (met.maintained.2.edge t time .electron).trans limitE
  linarith only [hot, edge, d, e]

/-- Use the actual fusion and absorbed-input observables in joules. No material
incidence, wall temperature or control on an angular distribution is needed. -/
theorem no_operating_pulse {s : PulseSpec} {h : PulseHistory s.duration}
    (goal : s.goal = .absorbedGain 1.69 (by norm_num))
    {b y ratio outer paid unit : ℝ} (scale : 0 < unit)
    (burn : b ∈ Set.Icc 0 (24942126161 / 1e12)) (extra : y ≤ 0.001)
    (volume : 1.27 ≤ ratio) (press : 84 + 3013 * b ≤ outer)
    (budget : 90 + ratio * outer ≤ paid + 3562 * y)
    (charge : paid * unit =
      (h.startupAbsorbed : ℝ) + ((h.volume 1).aux.total s.duration))
    (yieldBound : h.fusion.total s.duration ≤ (17589 * (b + y)) * unit) :
    ¬ FinitePulsePerformance s h := by
  intro met
  unfold FinitePulsePerformance at met
  rw [goal] at met
  have bounds := met.2
  change 0 ≤ _ ∧ 0 ≤ _ ∧ 0 < _ ∧ _ ≤ _ at bounds
  obtain ⟨_, _, pos, output⟩ := bounds
  have numerical := gain_ceiling burn extra volume press budget
  have ltOutput := mul_lt_mul_of_pos_right numerical scale
  rw [mul_assoc (1.582 : ℝ) paid unit, charge] at ltOutput
  linarith only [pos, yieldBound, ltOutput, output]

end PlasmaLean.Design.ExteriorBurnBudget
