/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Kernel.Fusion
public import PlasmaLean.Theory.Contract.FinitePulse
public import PlasmaLean.Theory.Contract.PulseGain
public import PlasmaLean.Theory.Kinetic.SheetCurrent
public import PlasmaLean.Theory.Stability.ConductingWallKink
public import PlasmaLean.Theory.Stability.ResistiveWall
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Minimum absorbed-gain duration for a uniformly filled close-wall core

The uniform Maxwellian D–T model supplies a pressure and fusion-power ceiling. Startup is
charged at least the full initial thermal energy. Combining these inputs with the flat-top gain
account and a zero exterior pressure gives an exclusion in seconds from the total sheet current.
-/

@[expose] public section

namespace PlasmaLean.Design.ShapedWallPulse

open PlasmaLean.Fusion PlasmaLean.Contract

/-- Uniform electron-plus-ion pressure in Pa at the common temperature T in keV. -/
noncomputable def uniformPressure (p : DTPlasma) (T : ℝ) : ℝ :=
  p.n * (1 + p.ionRatio) * (T * keV)

theorem thermalEnergy_eq (p : DTPlasma) (T : ℝ) :
    p.thermalEnergy T = 3 / 2 * uniformPressure p T * p.V := by
  unfold DTPlasma.thermalEnergy uniformPressure
  ring

/-- At fixed pressure and temperature, a physical quasineutral mixture cannot exceed the
uniform, pure 50:50 D–T value. The inequality is written without division. -/
theorem fusionPower_pressure_bound (p : DTPlasma) [hp : PhysicalPlasma p]
    (sv : ℝ → ℝ) {T : ℝ} (hT : 0 < T) (hsv : 0 ≤ sv T) :
    16 * (T * keV) ^ 2 * p.fusionPower sv T ≤
      fusionEnergy * sv T * (uniformPressure p T) ^ 2 * p.V := by
  have hk : 0 < keV := by norm_num [keV]
  have hE : 0 < fusionEnergy := by norm_num [fusionEnergy, keV]
  have hθ := mul_pos hT hk
  have hfrac : 2 * p.fuelFraction ≤ 1 + p.ionRatio := by
    linarith only [hp.fuel_le_one, hp.fuel_le_ions]
  have hden : 2 * p.fuelFraction * p.n * (T * keV) ≤ uniformPressure p T := by
    unfold uniformPressure
    linarith only [mul_le_mul_of_nonneg_right hfrac (mul_nonneg hp.n_pos.le hθ.le)]
  have hsq := pow_le_pow_left₀
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp.fuel_pos.le) hp.n_pos.le) hθ.le) hden 2
  have hpower := mul_le_mul_of_nonneg_right hsq
    (mul_nonneg (mul_nonneg hE.le hsv) hp.V_pos.le)
  unfold DTPlasma.fusionPower
  linarith only [hpower]

/-- An absorbed gain requires time to recover the charged thermal startup even if all
subsequent losses and sustaining input may be ignored for this necessary test. -/
theorem pressure_duration_of_gain (p : DTPlasma) [hp : PhysicalPlasma p]
    (pulse : FlatTopPulse) (sv : ℝ → ℝ) {T Q duration net : ℝ}
    (hT : 0 < T) (hsv : 0 ≤ sv T) (hQ : 0 < Q)
    (hstartup : p.thermalEnergy T ≤ pulse.startupAbsorbed)
    (hpower : pulse.fusionPower ≤ p.fusionPower sv T)
    (hgain : pulse.MeetsAt (.absorbedGain Q hQ) duration net) :
    24 * (T * keV) ^ 2 * Q ≤ fusionEnergy * sv T * uniformPressure p T * duration := by
  have hk : 0 < keV := by norm_num [keV]
  have hion := hp.fuel_pos.trans_le hp.fuel_le_ions
  have hpress : 0 < uniformPressure p T := by
    unfold uniformPressure
    exact mul_pos (mul_pos hp.n_pos (by linarith only [hion])) (mul_pos hT hk)
  have ht := hgain.1.1.le
  have hsupport := mul_nonneg pulse.sustaining_nonneg ht
  have hcharge : Q * p.thermalEnergy T ≤ p.fusionPower sv T * duration := calc
    Q * p.thermalEnergy T ≤ Q * (pulse.startupAbsorbed + pulse.sustainingPower * duration) :=
      mul_le_mul_of_nonneg_left (by linarith only [hstartup, hsupport]) hQ.le
    _ ≤ pulse.fusionPower * duration := hgain.2.2.2.2
    _ ≤ p.fusionPower sv T * duration := mul_le_mul_of_nonneg_right hpower ht
  have hcharged := mul_le_mul_of_nonneg_left hcharge (show 0 ≤ 16 * (T * keV) ^ 2 by positivity)
  rw [thermalEnergy_eq] at hcharged
  have hceiling := mul_le_mul_of_nonneg_right (fusionPower_pressure_bound p sv hT hsv) ht
  apply le_of_mul_le_mul_right _ (mul_pos hpress hp.V_pos)
  linarith only [hcharged, hceiling]

/-- On the close-wall branch the exterior pressure is zero and the prescribed meridional
period fixes the signed total toroidal current, including the interface sheet. -/
theorem current_duration_of_gain (p : DTPlasma) [PhysicalPlasma p]
    (pulse : FlatTopPulse) (sv : ℝ → ℝ) {T Q duration net a μ K I : ℝ}
    (hT : 0 < T) (hsv : 0 ≤ sv T) (hQ : 0 < Q) (ha : 0 < a) (hμ : 0 < μ)
    (hpressure : 8 * μ * uniformPressure p T = (K / a) ^ 2)
    (hcurrent : μ * I = 2 * Real.pi * K)
    (hstartup : p.thermalEnergy T ≤ pulse.startupAbsorbed)
    (hpower : pulse.fusionPower ≤ p.fusionPower sv T)
    (hgain : pulse.MeetsAt (.absorbedGain Q hQ) duration net) :
    768 * Real.pi ^ 2 * a ^ 2 * (T * keV) ^ 2 * Q ≤
      μ * I ^ 2 * fusionEnergy * sv T * duration := by
  have hgeometry := Stability.ConductingWallKink.close_wall_pressure_current
    ha hμ hpressure hcurrent
  have htime := pressure_duration_of_gain p pulse sv hT hsv hQ hstartup hpower hgain
  rw [← hgeometry]
  linarith only [mul_le_mul_of_nonneg_left htime (show 0 ≤ 32 * Real.pi ^ 2 * a ^ 2 by positivity)]

/-- A strict failure of the current-duration budget rules out the declared absorbed gain. -/
theorem no_gain_of_short_pulse (p : DTPlasma) [PhysicalPlasma p]
    (pulse : FlatTopPulse) (sv : ℝ → ℝ) {T Q duration net a μ K I : ℝ}
    (hT : 0 < T) (hsv : 0 ≤ sv T) (hQ : 0 < Q) (ha : 0 < a) (hμ : 0 < μ)
    (hpressure : 8 * μ * uniformPressure p T = (K / a) ^ 2)
    (hcurrent : μ * I = 2 * Real.pi * K)
    (hstartup : p.thermalEnergy T ≤ pulse.startupAbsorbed)
    (hpower : pulse.fusionPower ≤ p.fusionPower sv T)
    (hshort : μ * I ^ 2 * fusionEnergy * sv T * duration <
      768 * Real.pi ^ 2 * a ^ 2 * (T * keV) ^ 2 * Q) :
    ¬ pulse.MeetsAt (.absorbedGain Q hQ) duration net :=
  fun h => hshort.not_ge (current_duration_of_gain p pulse sv hT hsv hQ ha hμ
    hpressure hcurrent hstartup hpower h)

private theorem reactivity_ten_le (sv : ℝ → ℝ) [BoschHaleDT sv] : sv 10 ≤ 1.148e-22 :=
  (BoschHaleDT.windows (sv := sv) ⟨9, 10, 8.550e-23, 1.148e-22⟩
    (by simp [boschHaleWindows]) 10 (by norm_num) (by norm_num)).2

/-- At 10 keV and at most 320435.3268 Pa, the supplied Bosch–Hale window excludes
absorbed gain ten at or before 5.94 seconds for cold startup. -/
theorem reference_gain_ten_duration (p : DTPlasma) [PhysicalPlasma p]
    (pulse : FlatTopPulse) (sv : ℝ → ℝ) [BoschHaleDT sv] {duration net : ℝ}
    (hp : uniformPressure p 10 ≤ 320435.3268)
    (hstartup : p.thermalEnergy 10 ≤ pulse.startupAbsorbed)
    (hpower : pulse.fusionPower ≤ p.fusionPower sv 10)
    (hgain : pulse.MeetsAt (.absorbedGain 10 (by norm_num)) duration net) :
    5.94 < duration := by
  have hσ := BoschHaleDT.nonneg (sv := sv) 10 (by norm_num)
  have hE : 0 ≤ fusionEnergy := by norm_num [fusionEnergy, keV]
  have hbudget := pressure_duration_of_gain p pulse sv (by norm_num) hσ
    (by norm_num) hstartup hpower hgain
  have hcap : fusionEnergy * sv 10 * uniformPressure p 10 ≤
      fusionEnergy * 1.148e-22 * 320435.3268 := calc
    _ ≤ fusionEnergy * sv 10 * 320435.3268 := mul_le_mul_of_nonneg_left hp (mul_nonneg hE hσ)
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (reactivity_ten_le sv) hE)
      (by norm_num)
  have hmax := hbudget.trans (mul_le_mul_of_nonneg_right hcap hgain.1.1.le)
  norm_num [fusionEnergy, keV] at hmax
  linarith only [hmax]

/-- The 4 MA operating cap on a 1 m close-wall core excludes gain ten by 29.91 seconds,
even if density is reduced to meet that current cap. -/
theorem reference_current_cap_gain_ten_duration (p : DTPlasma) [PhysicalPlasma p]
    (pulse : FlatTopPulse) (sv : ℝ → ℝ) [BoschHaleDT sv] {duration net μ K I : ℝ}
    (hμ : 0 < μ) (hμhi : μ ≤ 1.256638e-6) (hI : |I| ≤ 4000000)
    (hpressure : 8 * μ * uniformPressure p 10 = (K / 1) ^ 2)
    (hcurrent : μ * I = 2 * Real.pi * K)
    (hstartup : p.thermalEnergy 10 ≤ pulse.startupAbsorbed)
    (hpower : pulse.fusionPower ≤ p.fusionPower sv 10)
    (hgain : pulse.MeetsAt (.absorbedGain 10 (by norm_num)) duration net) :
    29.91 < duration := by
  have hσ := BoschHaleDT.nonneg (sv := sv) 10 (by norm_num)
  have hi := pow_le_pow_left₀ (abs_nonneg I) hI 2
  rw [sq_abs] at hi
  have hmag := mul_le_mul hμhi hi (sq_nonneg I) (by norm_num)
  have hE : 0 ≤ fusionEnergy := by norm_num [fusionEnergy, keV]
  have hcap := mul_le_mul (mul_le_mul_of_nonneg_right hmag hE) (reactivity_ten_le sv) hσ
    (show 0 ≤ 1.256638e-6 * (4000000 : ℝ) ^ 2 * fusionEnergy by positivity)
  have hbudget := current_duration_of_gain p pulse sv (by norm_num) hσ (by norm_num)
    (by norm_num) hμ hpressure hcurrent hstartup hpower hgain
  have hmax := hbudget.trans (mul_le_mul_of_nonneg_right hcap hgain.1.1.le)
  have hpi := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3.141592) Real.pi_gt_d6.le 2
  norm_num [fusionEnergy, keV] at hmax hpi
  linarith only [hmax, hpi]

/-- At the 10 keV reference pressure, absorbed gain ten and a factor-100 displacement
budget are incompatible for a growing-mode seed with rate at least 80 per second.
The modal rate and seed are physical inputs. All prefixes matter, including the endpoint. -/
theorem no_reference_gain_with_growing_seed (p : DTPlasma) [PhysicalPlasma p]
    (pulse : FlatTopPulse) (sv : ℝ → ℝ) [BoschHaleDT sv]
    {duration net rate seed cap : ℝ}
    (hp : uniformPressure p 10 ≤ 320435.3268)
    (hstartup : p.thermalEnergy 10 ≤ pulse.startupAbsorbed)
    (hpower : pulse.fusionPower ≤ p.fusionPower sv 10)
    (hrate : 80 ≤ rate) (hseed : 0 < seed) (hcap : cap ≤ 100 * seed)
    (hwall : Stability.ResistiveWall.WithinDisplacement seed cap rate duration) :
    ¬ pulse.MeetsAt (.absorbedGain 10 (by norm_num)) duration net := by
  intro hgain
  have ht := reference_gain_ten_duration p pulse sv hp hstartup hpower hgain
  have hd : 0 ≤ duration := by linarith
  have hg := mul_le_mul_of_nonneg_right hrate hd
  have hexp : 100 < Real.exp (rate * duration) := by
    linarith only [Real.add_one_le_exp (rate * duration), ht, hg]
  have hfinal := hwall duration ⟨hd, le_rfl⟩
  linarith only [hfinal, hcap, mul_lt_mul_of_pos_left hexp hseed]

/-- A realization that obeys localized weak Maxwell–Ampère with diffuse bulk carriers
and regular electric endpoints cannot use a fixed, nonzero magnetic jump as its exact
mean field on a positive pulse. This excludes this particular equilibrium witness. -/
theorem no_sharp_sheet_transport {D Θ E : Type*} (c : Bridge.DesignContracts D Θ E)
    (spec : D → Θ → PulseSpec) (kinetics : ∀ d θ, E → PulseKinetics (spec d θ).duration)
    (realizes : ∀ d θ, E → PulseHistory (spec d θ).duration → Prop)
    (d : D) (θ : Θ) (e : E) {sheet : ℝ} (hsheet : 0 < sheet)
    (hAmpere : ∀ h, realizes d θ e h → ∃ J disp : ℕ → ℝ,
      Filter.Tendsto J Filter.atTop (nhds 0) ∧ Filter.Tendsto disp Filter.atTop (nhds 0) ∧
      ∀ n, (spec d θ).duration * sheet ≤ J n + disp n) :
    ¬ (c.withFinitePulse spec kinetics realizes).transport d θ e := by
  rintro ⟨h, hr, _, _⟩
  obtain ⟨J, disp, hJ, he, hA⟩ := hAmpere h hr
  exact SheetCurrent.no_diffuse_exact_pulse (spec d θ).duration_pos hsheet hJ he hA

end PlasmaLean.Design.ShapedWallPulse
