/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Contract.FinitePulse
public import PlasmaLean.Design.CoupledCollisionalBurn
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! # Operating contract for a protected 1.5-second reacting pulse

The record contains physical moments and signed rates. Its projection uses the
combined kinetic flux convention. Alpha deposition counts the energy of a born
alpha at its first thermal refresh. No external auxiliary power or fuel is added.
The companion note derives the moment inputs from the smooth N-275 solution. -/
public section
noncomputable section
namespace PlasmaLean.Design.ProtectedPulsePerformance

open Contract MeasureTheory Set
open scoped NNReal

/-- A lower bound in m³ on protected hot volume inside each control surface. -/
@[expose] def overlap (V : ℝ≥0) (r : ℝ) : ℝ≥0 :=
  V * (Real.toNNReal (min 0.64 (0.99 * r))) ^ 2

/-- Declared lower number density in m⁻³. -/
@[expose] def densityTarget : PulseSpecies → ℝ≥0
  | .electron => 1e20
  | .deuterium | .tritium => 4.3e19

/-- Core pressure temperature in keV. -/
@[expose] def temperatureTarget : PulseSpecies → ℝ
  | .electron => 15
  | .deuterium | .tritium => 13.75

/-- V is the volume of the full radius-one reference torus. The empty tritium
edge uses zero temperature. Wall temperature is supplied by the insulated model. -/
@[expose] def operatingPoint (V : ℝ≥0) : PulseSpec where
  duration := 1.5
  duration_pos := by norm_num
  coreRadius := ⟨0.60, by constructor <;> norm_num⟩
  temperatureFloor i _ _ := ⟨temperatureTarget i, by cases i <;> norm_num [temperatureTarget]⟩
  densityFloor i _ _ := ⟨densityTarget i, by cases i <;> norm_num [densityTarget]⟩
  energyFloor r _ := 80 * 5e19 * 1.602176634e-16 * overlap V r
  inventoryFloor i r _ := densityTarget i * overlap V r
  auxLimit _ := 0
  fuelingLimit _ _ := 0
  edgeLimit _ := 0.1
  wallTempLimit := 305
  wallFluxLimit := 600
  initialFastEnergy := 0
  goal := .absorbedGain 1.69 (by norm_num)

/-- The lower microscopic rate up to 4% is sufficient for a *fixed* time.
Monotone depletion also covers an earlier crossing. -/
theorem fixed_burn {b db : ℝ → ℝ} (zero : b 0 = 0)
    (mono : MonotoneOn b (Icc 0 1.5)) (cont : ContinuousOn b (Icc 0 1.5))
    (der : ∀ t ∈ Ioo 0 1.5, HasDerivAt b (db t) t)
    (rate : ∀ t ∈ Ioo 0 1.5, b t ≤ 0.04 → 0.005 * (1.749 - 20 * b t) ≤ db t) :
    0.0121 < b 1.5 := by
  by_contra! no
  have endpoint : (1.5 : ℝ) ∈ Icc 0 1.5 := by constructor <;> norm_num
  have h := Stability.TiltedWallPulse.energy_comparison (F := fun t => 0.08745 - b t)
    (dF := fun t => -db t) (k := -0.1) (continuousOn_const.sub cont)
    (fun t ht => (der t ht).const_sub _)
    (fun t ht => by
      have small := (mono (Ioo_subset_Icc_self ht) endpoint ht.2.le).trans no
      linarith only [rate t ht (by linarith only [small])]) endpoint
  norm_num [zero, Real.exp_neg] at h
  have e := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.15) 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at e
  have fact : (0.07535 : ℝ) ≤ 0.08745 / Real.exp 0.15 := by
    rw [div_eq_mul_inv]
    linarith only [h, no]
  linarith only [(le_div_iff₀ (Real.exp_pos _)).mp fact, e]

/-- At ν=1 and single-particle microscopic loss rate at most 0.09/s the actual
pressure moment retains its floor, even after an early 4% crossing. -/
theorem fuel_moment {Z dZ : ℝ → ℝ} (cont : ContinuousOn Z (Icc 0 1.5))
    (der : ∀ t ∈ Ioo 0 1.5, HasDerivAt Z (dZ t) t)
    (rate : ∀ t ∈ Ioo 0 1.5, -1.09 * Z t ≤ dZ t) (initial : 0 ≤ Z 0)
    {t : ℝ} (ht : t ∈ Icc 0 1.5) : 0 ≤ Z t := by
  have h := Stability.TiltedWallPulse.energy_comparison (F := fun t => -Z t)
    (dF := fun t => -dZ t) (k := -1.09) cont.neg (fun t h => (der t h).neg)
    (fun t h => by linarith only [rate t h]) ht
  exact neg_nonpos.mp (h.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr initial)
    (Real.exp_nonneg _)))

/-- Derive the scalar barrier used for one surviving fuel species from its
actual pressure moment, decreasing count, unit refresh rate and 0.09/s hazard. -/
theorem fuel_barrier {n dn Q dQ : ℝ} (depletion : dn ≤ 0)
    (moment : 22.5 * n - 1.09 * Q ≤ dQ) :
    -1.09 * (Q - (22.5 / 1.09) * n) ≤ dQ - (22.5 / 1.09) * dn := by
  linarith only [depletion, moment]

/-- Uniform hot pressure and energy-density floors, ignoring every alpha.
Density ratios are per initial pair and temperatures use pressure temperatures. -/
theorem hot_pressure {d t e θD θT θe p : ℝ} (hd : 0.865 ≤ d) (ht : 0.865 ≤ t)
    (he : 2 ≤ e) (td : 13.75 ≤ θD) (tt : 13.75 ≤ θT) (te : 15 ≤ θe)
    (measured : 5e19 * Fusion.keV * (d * θD + t * θT + e * θe) ≤ p) :
    430885 < p := by
  have D := mul_le_mul hd td (by norm_num : (0 : ℝ) ≤ 13.75) (by linarith only [hd])
  have T := mul_le_mul ht tt (by norm_num : (0 : ℝ) ≤ 13.75) (by linarith only [ht])
  have E := mul_le_mul he te (by norm_num : (0 : ℝ) ≤ 15) (by linarith only [he])
  norm_num [Fusion.keV] at measured
  linarith only [measured, D, T, E]

/-- An all-radius reserve is obtained by integrating a nonnegative measured
quantity over the actual part of the volume that contains the hot comparison. -/
theorem reserve_of_overlap {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (A : Set X) (meas : MeasurableSet A) (f : X → ℝ) (int : Integrable f μ)
    {floor size : ℝ} (hf : 0 ≤ floor) (hot : ∀ x ∈ A, floor ≤ f x)
    (elsewhere : ∀ x ∉ A, 0 ≤ f x) (area : size ≤ μ.real A) :
    floor * size ≤ ∫ x, f x ∂μ := by
  have low : Integrable (A.indicator (fun _ => floor)) μ := (integrable_const _).indicator meas
  have h := integral_mono low int (fun x => by
    by_cases hx : x ∈ A
    · simpa [hx] using hot x hx
    · simpa [hx] using elsewhere x hx)
  rw [integral_indicator_const _ meas, smul_eq_mul] at h
  linarith only [h, mul_le_mul_of_nonneg_left area hf]

/-- At most 80% of a newborn cohort is first refreshed during this gate. -/
theorem first_refresh_fraction {age : ℝ} (upper : age ≤ 1.5) :
    1 - Real.exp (-age) ≤ 0.8 := by
  have h3 : Real.exp 1 ^ 3 < (2.72 : ℝ) ^ 3 := by
    apply pow_lt_pow_left₀ (by linarith only [Real.exp_one_lt_d9]) (Real.exp_pos _).le (by norm_num)
  have eq : Real.exp 1.5 ^ 2 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    norm_num
  have small : Real.exp age ≤ 5 := by
    apply (Real.exp_le_exp.mpr upper).trans
    nlinarith only [h3, eq, Real.exp_pos 1.5]
  rw [Real.exp_neg, ← one_div]
  have h := (le_div_iff₀ (Real.exp_pos age)).mpr
    (show (0.2 : ℝ) * Real.exp age ≤ 1 by linarith only [small])
  linarith only [h]

/-- Compare the time integral over *all* cohorts to the fixed fusion kernel's
3.5 MeV nuclear-alpha allowance. The 4210 keV includes a 100 keV work margin. -/
theorem alpha_cohorts {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1.5) (birth : ℝ → ℝ)
    (hb : IntervalIntegrable birth volume 0 t) (nonneg : ∀ s ∈ Icc 0 t, 0 ≤ birth s)
    (ci : IntervalIntegrable (fun s => (1 - Real.exp (-(t - s))) * birth s) volume 0 t)
    {actual : ℝ} (first : actual ≤ 4210 * Fusion.keV *
      ∫ s in (0 : ℝ)..t, (1 - Real.exp (-(t - s))) * birth s) :
    actual ≤ Fusion.alphaEnergy * ∫ s in (0 : ℝ)..t, birth s := by
  have cmp := intervalIntegral.integral_mono_on ht.1 ci (hb.const_mul 0.8)
    (fun s hs => mul_le_mul_of_nonneg_right
      (first_refresh_fraction (by linarith only [ht.2, hs.1] : t - s ≤ 1.5)) (nonneg s hs))
  rw [intervalIntegral.integral_const_mul] at cmp
  have count := intervalIntegral.integral_nonneg (μ := volume) ht.1 nonneg
  norm_num [Fusion.keV, Fusion.alphaEnergy] at first ⊢
  simp only [neg_sub] at cmp
  linarith only [first, cmp, count]

/-- Raw measurements on the declared nested physical cuts. Signed loss includes
measured heat currents, parent removal, electric work and the bulk-energy correction. -/
structure Measurements where
  density : PulseSpecies → ℝ → ℝ → ℝ
  temperature : PulseSpecies → ℝ → ℝ → ℝ
  counts : PulseSpecies → ℝ → ℝ → ℝ
  energy : ℝ → ℝ → ℝ
  particles : PulseSpecies → ℝ → PulseRate 1.5
  events : ℝ → PulseRate 1.5
  deposited : ℝ → PulseRate 1.5
  signedLoss : ℝ → PulseRate 1.5
  radialField : ℝ → ℝ → ℝ
  incident : ℝ → ℝ
  startup : ℝ≥0
  grossElectric : ℝ≥0
  drawnElectric : ℝ≥0

/-- Laboratory nuclear mass-difference power from the counted binary rate. -/
@[expose] def release (b : PulseRate 1.5) : PulseRate 1.5 :=
  ⟨fun s => Fusion.fusionEnergy * b.rate s, b.integrable.const_mul _⟩

private theorem released_total (b : PulseRate 1.5) (t : ℝ) :
    (release b).total t = Fusion.fusionEnergy * b.total t :=
  intervalIntegral.integral_const_mul _ _

/-- Turn tagged measurements into a whole history, retaining all signed crosses
in the combined measured channels. The ideal material is isothermal at 300 K. -/
@[expose] def history (m : Measurements) : PulseHistory 1.5 where
  volume r := {
    species := fun i => {
      density := m.density i r
      temperature := m.temperature i r
      inventory := m.counts i r
      fueling := .const _ 0
      otherSource := .const _ 0
      neoParticles := .const _ 0
      otherParticles := m.particles i r
      neoHeat := .const _ 0
      turbulentHeat := .const _ 0 }
    energy := m.energy r
    fusion := release (m.events r)
    aux := .const _ 0
    alphaDep := m.deposited r
    radiation := .const _ 0
    otherLoss := m.signedLoss r }
  radialElectricField := m.radialField
  startupAbsorbed := m.startup
  grossCycleElectric := m.grossElectric
  drawnCycleElectric := m.drawnElectric
  wallTemperature _ := 300
  wallHeatFlux := m.incident

/-- Electrons are conserved by fusion and one ion of each fuel is removed. -/
@[expose] def consumption : PulseSpecies → ℝ
  | .electron => 0
  | .deuterium | .tritium => 1

private theorem factor_burned (i : PulseSpecies) (b : PulseRate 1.5) (t : ℝ) :
    i.burned ((release b).total t) = consumption i * b.total t := by
  have hn : Fusion.fusionEnergy ≠ 0 := by norm_num [Fusion.fusionEnergy, Fusion.keV]
  cases i <;> simp [PulseSpecies.burned, released_total, consumption, hn]

/-- Packet budgets use prefix integrals of the physical local rates rather than
algebraically filling the source after measuring the stored energy. -/
theorem prefix_balance {T t : ℝ} (ht : t ∈ Icc 0 T) (X : ℝ → ℝ) (s l : PulseRate T)
    (der : ∀ u ∈ Icc 0 T, HasDerivAt X (s.rate u - l.rate u) u) :
    X t = X 0 + s.total t - l.total t := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := X) (a := 0) (b := t)
    (fun u hu => der u (by rw [uIcc_of_le ht.1] at hu; exact ⟨hu.1, hu.2.trans ht.2⟩))
    ((s.intervalIntegrable_prefix ht).sub (l.intervalIntegrable_prefix ht))
  rw [intervalIntegral.integral_sub (s.intervalIntegrable_prefix ht)
    (l.intervalIntegrable_prefix ht)] at h
  unfold PulseRate.total
  linarith only [h]

/-- Physical input conditions for the kinetic moment projection. All fluxes and
losses are from the same solution and primitive species/event balances.
The reference volume is m³ and deposited, stored, and startup energies are J. -/
structure PhysicalInputs (V : ℝ≥0) (m : Measurements) : Prop where
  positiveVolume : 0 < V
  heatRate : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1.5,
    HasDerivAt (m.energy r) ((m.deposited r).rate t - (m.signedLoss r).rate t) t
  numberRate : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ i, ∀ t ∈ Icc (0 : ℝ) 1.5,
    HasDerivAt (m.counts i r) (-consumption i * (m.events r).rate t - (m.particles i r).rate t) t
  hotCounts : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1.5, ∀ i,
    (densityTarget i : ℝ) * overlap V r ≤ m.counts i r t
  hotEnergy : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1.5,
    (80 * 5e19 * Fusion.keV) * overlap V r ≤ m.energy r t
  core : ∀ r ∈ Icc (0 : ℝ) 0.60, ∀ t ∈ Icc (0 : ℝ) 1.5, ∀ i,
    (densityTarget i : ℝ) ≤ m.density i r t ∧ temperatureTarget i ≤ m.temperature i r t
  cold : ∀ t ∈ Icc (0 : ℝ) 1.5, ∀ i, m.temperature i 1 t ≤ 0.1
  wall : ∀ t ∈ Icc (0 : ℝ) 1.5, m.incident t ∈ Icc (0 : ℝ) 546
  localEvents : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1.5,
    (m.events r).rate t ∈ Icc 0 ((m.events 1).rate t)
  localDeposit : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1.5,
    (m.deposited r).rate t ∈ Icc 0 ((m.deposited 1).rate t)
  firstRefresh : ∀ t ∈ Icc (0 : ℝ) 1.5, (m.deposited 1).total t ≤ 4210 * Fusion.keV *
    ∫ u in (0 : ℝ)..t, (1 - Real.exp (-(t - u))) * (m.events 1).rate u
  startupPositive : 0 < m.startup
  startupBound : (m.startup : ℝ) ≤
    (94 * 0.75 ^ 2 + 0.6 * (1e13 / 5e19) * 1.00034 ^ 2) * (5e19 * V * Fusion.keV)
  hotEvents : 0.0121 * 0.65 ^ 2 * (5e19 * V) ≤ (m.events 1).total 1.5

/-- The full finite-pulse C2/C5 predicate for the fixed 1.5 s operating point. -/
theorem performance {V : ℝ≥0} {m : Measurements} (h : PhysicalInputs V m) :
    FinitePulsePerformance (operatingPoint V) (history m) := by
  have hm : 0 < Fusion.fusionEnergy := by norm_num [Fusion.fusionEnergy, Fusion.keV]
  have ef r (hr : r ∈ Ioc (0 : ℝ) 1) t (ht : t ∈ Icc (0 : ℝ) 1.5) :=
    prefix_balance ht (m.energy r) (m.deposited r) (m.signedLoss r) (h.heatRate r hr)
  have nf r (hr : r ∈ Ioc (0 : ℝ) 1) i t (ht : t ∈ Icc (0 : ℝ) 1.5) :
      m.counts i r t = m.counts i r 0 - consumption i * (m.events r).total t -
        (m.particles i r).total t := by
    let neg : PulseRate 1.5 := ⟨fun s => -consumption i * (m.events r).rate s,
      (m.events r).integrable.const_mul _⟩
    have b := prefix_balance ht (m.counts i r) neg (m.particles i r) (h.numberRate r hr i)
    have b' : neg.total t = -consumption i * (m.events r).total t :=
      intervalIntegral.integral_const_mul _ _
    rw [b'] at b
    linarith only [b]
  have trans : FinitePulseTransport (operatingPoint V) (history m) := by
    apply FinitePulseTransport.of_profile_floors
    · intro r hr t ht
      simp [operatingPoint, history, PulseVolume.remainingHeat, PulseVolume.neoEnergy,
        PulseSpecies.sum, PulseRate.total_const]
      linarith only [ef r hr t ht]
    · intro r hr t ht i
      simp [operatingPoint, history, PulseVolume.remainingParticles, factor_burned,
        PulseRate.total_const]
      linarith only [nf r hr i t ht]
    · intro r hr t ht
      simpa [operatingPoint, history, Fusion.keV] using h.hotEnergy r hr t ht
    · intro r hr t ht i
      simpa [operatingPoint, history] using h.hotCounts r hr t ht i
  have limits : PulseOperatingLimits (operatingPoint V) (history m) := by
    refine ⟨h.core, h.cold, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      simp [history, operatingPoint]
    · intro t ht i
      simp [history, operatingPoint]
    · intro t ht
      have w := h.wall t ht
      exact ⟨⟨by norm_num [history], by norm_num [history, operatingPoint]⟩,
        w.1, w.2.trans (by norm_num [operatingPoint])⟩
    · intro r hr t ht
      have b := h.localEvents r hr t ht
      refine ⟨⟨le_rfl, le_rfl⟩, h.localDeposit r hr t ht, le_rfl, ?_, fun _ => ⟨le_rfl, le_rfl⟩⟩
      exact ⟨mul_nonneg hm.le b.1, mul_le_mul_of_nonneg_left b.2 hm.le⟩
    · intro t ht
      have one : (1 : ℝ) ∈ Ioc 0 1 := by constructor <;> norm_num
      have hi := (m.events 1).intervalIntegrable_prefix ht
      have hc : Continuous (fun u : ℝ => 1 - Real.exp (-(t - u))) := by fun_prop
      have ha := alpha_cohorts ht _ hi
        (fun s hs => (h.localEvents 1 one s ⟨hs.1, hs.2.trans ht.2⟩).1)
        (hi.continuousOn_mul hc.continuousOn) (h.firstRefresh t ht)
      change _ ≤ 0 + (Fusion.alphaEnergy / Fusion.fusionEnergy) * (release _).total t
      rw [zero_add, released_total, ← mul_assoc, div_mul_cancel₀ _ hm.ne']
      exact ha
  have out := h.hotEvents
  have paid := h.startupBound
  have vol : 0 ≤ (V : ℝ) := V.2
  have hp : 0 < (m.startup : ℝ) := h.startupPositive
  change (_ ∧ _) ∧ _ ≤ _ ∧ _ ≤ _ ∧ _ < _ ∧ _ ≤ _
  refine ⟨⟨trans, limits⟩, hp.le, ?_, ?_, ?_⟩
  · simp [history, operatingPoint, PulseRate.total_const]
  · simpa [history, operatingPoint, PulseRate.total_const] using hp
  · change 1.69 * (_ + (PulseRate.const 1.5 0).total 1.5) ≤ (release _).total 1.5
    rw [PulseRate.total_const, mul_zero, add_zero, released_total]
    change 1.69 * (m.startup : ℝ) ≤ Fusion.fusionEnergy * (m.events 1).total 1.5
    norm_num [Fusion.fusionEnergy, Fusion.keV] at paid out ⊢
    linarith only [paid, out, vol]

end PlasmaLean.Design.ProtectedPulsePerformance
