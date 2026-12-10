/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.BurnWindow
public import PlasmaLean.Design.ShapedWallSize
public import PlasmaLean.Theory.Contract.FinitePulse
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Tritium inventory required to operate a shaped wall

All stocks and replenishments count tritium ions. A mass limit is converted to a count
using the same mass per ion on both sides. The whole-vessel ledger includes fuel sources
and signed transport through the boundary. A cap on injected fuel alone bounds effective
replenishment only after the other sources and incoming flux have been accounted for.
The operating point supplies the occupied volume, a lower bound on its contribution to
fusion power, and the inventory retained at the end of the pulse.
-/

public section
noncomputable section
namespace PlasmaLean.Design.ShapedWallFuel

open Set PlasmaLean.Contract PlasmaLean.Fusion

/-- Signed non-fusion contribution to the whole-device tritium inventory on a pulse prefix.
Any bound on gross replenishment that counts all incoming channels bounds this quantity. -/
@[expose] def replenishment {T : ℝ} (h : PulseHistory T) (t : ℝ) : ℝ :=
  let p := (h.volume 1).species .tritium
  p.fueling.total t + p.otherSource.total t - p.otherParticles.total t - p.neoParticles.total t

/-- A pointwise limit on external fueling contributes at most `duration * rate`. The
remaining allowance explicitly covers other sources and signed boundary inflow. -/
theorem replenishment_le_of_fueling_limit {s : PulseSpec} {h : PulseHistory s.duration}
    (c : PulseOperatingLimits s h) {rate otherAllowed : ℝ}
    (hlimit : ∀ t ∈ Icc 0 s.duration, (s.fuelingLimit .tritium t : ℝ) ≤ rate)
    (hother : let p := (h.volume 1).species .tritium
      p.otherSource.total s.duration - p.otherParticles.total s.duration -
        p.neoParticles.total s.duration ≤ otherAllowed) :
    replenishment h s.duration ≤ s.duration * rate + otherAllowed := by
  have hin := ((h.volume 1).species .tritium).fueling.total_mono (PulseRate.const s.duration rate)
    (fun t ht => (c.fueling t ht .tritium).2.trans (hlimit t ht))
    (t := s.duration) ⟨s.duration_pos.le, le_rfl⟩
  rw [PulseRate.total_const] at hin
  dsimp only at hother
  unfold replenishment
  linarith only [hin, hother]

/-- Conservation equates surviving plus consumed tritium to initial stock plus replenishment. -/
theorem stock_identity {s : PulseSpec} {h : PulseHistory s.duration}
    (c : FinitePulseTransport s h) {t : ℝ} (ht : t ∈ Icc 0 s.duration) :
    ((h.volume 1).species .tritium).inventory t + h.fusion.total t / fusionEnergy =
      ((h.volume 1).species .tritium).inventory 0 + replenishment h t := by
  have hb := c.particlesBalance 1 ⟨by norm_num, le_rfl⟩ t ht .tritium
  dsimp only [PulseVolume.remainingParticles, PulseSpecies.burned] at hb
  unfold replenishment PulseHistory.fusion
  linarith only [hb]

/-- A final inventory target and a lower bound on the burn rate give a necessary supply
test. The available initial stock and allowed cumulative replenishment are separate inputs. -/
theorem stock_required {s : PulseSpec} {h : PulseHistory s.duration}
    (c : FinitePulseTransport s h) {initial allowed target burnRate : ℝ}
    (hstock : ((h.volume 1).species .tritium).inventory 0 ≤ initial)
    (hsupply : replenishment h s.duration ≤ allowed)
    (htarget : target ≤ ((h.volume 1).species .tritium).inventory s.duration)
    (hburn : ∀ t ∈ Icc 0 s.duration, burnRate * fusionEnergy ≤ h.fusion.rate t) :
    target + s.duration * burnRate ≤ initial + allowed := by
  have ht : s.duration ∈ Icc 0 s.duration := ⟨s.duration_pos.le, le_rfl⟩
  have he := (PulseRate.const s.duration (burnRate * fusionEnergy)).total_mono h.fusion hburn ht
  rw [PulseRate.total_const] at he
  have hE : 0 < fusionEnergy := by norm_num [fusionEnergy, keV]
  have hb : s.duration * burnRate ≤ h.fusion.total s.duration / fusionEnergy :=
    (le_div_iff₀ hE).2 (by linarith only [he])
  linarith only [stock_identity c ht, hstock, hsupply, htarget, hb]

/-- When burn exceeds allowed replenishment per second, the excess initial stock divided
by the rate deficit is an upper bound on pulse duration. -/
theorem duration_le_of_deficit {s : PulseSpec} {h : PulseHistory s.duration}
    (c : FinitePulseTransport s h) {initial allowedRate target burnRate : ℝ}
    (hstock : ((h.volume 1).species .tritium).inventory 0 ≤ initial)
    (hsupply : replenishment h s.duration ≤ s.duration * allowedRate)
    (htarget : target ≤ ((h.volume 1).species .tritium).inventory s.duration)
    (hburn : ∀ t ∈ Icc 0 s.duration, burnRate * fusionEnergy ≤ h.fusion.rate t)
    (hdeficit : allowedRate < burnRate) :
    s.duration ≤ (initial - target) / (burnRate - allowedRate) := by
  apply (le_div_iff₀ (sub_pos.mpr hdeficit)).2
  linarith only [stock_required c hstock hsupply htarget hburn]

/-- Pure equimolar D–T core. `density` is the density of each fuel species in m⁻³
and `hotVolume` is the actual occupied volume in m³. -/
@[expose] def fuelCore (density hotVolume : ℝ) : DTPlasma :=
  ⟨2 * density, hotVolume, 1, 1, 1⟩

/-- Fusion power in a homogeneous core counts unlike pairs once. -/
theorem fuelCore_power (density hotVolume : ℝ) (sv : ℝ → ℝ) (temp : ℝ) :
    (fuelCore density hotVolume).fusionPower sv temp =
      hotVolume * density ^ 2 * sv temp * fusionEnergy := by
  simp only [fuelCore, DTPlasma.fusionPower]
  ring

/-- Exact burn for a constant-temperature reference core carrying the entire fusion rate.
The expression uses the actual supplied reactivity at that temperature. -/
theorem burned_constant_core (duration density hotVolume : ℝ) (sv : ℝ → ℝ) (temp : ℝ) :
    PulseSpecies.tritium.burned
      ((PulseRate.const duration
        ((fuelCore density hotVolume).fusionPower sv temp)).total duration) =
      duration * hotVolume * density ^ 2 * sv temp := by
  rw [PulseRate.total_const, fuelCore_power]
  change _ / fusionEnergy = _
  apply (div_eq_iff (by norm_num [fusionEnergy, keV] : fusionEnergy ≠ 0)).2
  ring

/-- A contribution from a core staying in the 10–11 keV window supplies a uniform burn
floor throughout the pulse. Other regions can contribute additional fusion. -/
theorem window_burn_rate {s : PulseSpec} {h : PulseHistory s.duration}
    {density hotVolume : ℝ} (hV : 0 ≤ hotVolume) (sv : ℝ → ℝ) [BoschHaleDT sv]
    (temp : ℝ → ℝ) (hwin : ∀ t ∈ Icc 0 s.duration, temp t ∈ Icc 10 11)
    (hrate : ∀ t ∈ Icc 0 s.duration,
      (fuelCore density hotVolume).fusionPower sv (temp t) ≤ h.fusion.rate t) :
    ∀ t ∈ Icc 0 s.duration,
      hotVolume * density ^ 2 * 1.124e-22 * fusionEnergy ≤ h.fusion.rate t := by
  intro t ht
  have htemp := hwin t ht
  have hsv := BurnWindow.sv_ge_on_ten_eleven sv htemp.1 htemp.2
  have hE : 0 ≤ fusionEnergy := by norm_num [fusionEnergy, keV]
  calc
    _ ≤ hotVolume * density ^ 2 * sv (temp t) * fusionEnergy :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsv (mul_nonneg hV (sq_nonneg _))) hE
    _ = _ := (fuelCore_power _ _ _ _).symm
    _ ≤ _ := hrate t ht

/-- Volume-proportional stock requirement for any wall. `volumeFloor` bounds the actual
vessel volume from below. The independently specified hot fraction must be present
throughout the pulse and the final tritium inventory must contain its prescribed density. -/
theorem window_stock_required {s : PulseSpec} {h : PulseHistory s.duration}
    (c : FinitePulseTransport s h)
    {initial allowed density hotVolume fraction vessel volumeFloor : ℝ}
    (hn : 0 ≤ density) (hV : 0 ≤ hotVolume) (hf : fraction ∈ Icc 0 1)
    (hvolume : volumeFloor ≤ vessel) (hhot : fraction * vessel ≤ hotVolume)
    (hstock : ((h.volume 1).species .tritium).inventory 0 ≤ initial)
    (hsupply : replenishment h s.duration ≤ allowed)
    (htarget : hotVolume * density ≤ ((h.volume 1).species .tritium).inventory s.duration)
    (sv : ℝ → ℝ) [BoschHaleDT sv] (temp : ℝ → ℝ)
    (hwin : ∀ t ∈ Icc 0 s.duration, temp t ∈ Icc 10 11)
    (hrate : ∀ t ∈ Icc 0 s.duration,
      (fuelCore density hotVolume).fusionPower sv (temp t) ≤ h.fusion.rate t) :
    fraction * volumeFloor * density * (1 + s.duration * density * 1.124e-22) ≤
      initial + allowed := by
  have hcap := stock_required c hstock hsupply htarget (window_burn_rate hV sv temp hwin hrate)
  have hsize := (mul_le_mul_of_nonneg_left hvolume hf.1).trans hhot
  have htime := s.duration_pos.le
  calc
    _ ≤ hotVolume * density * (1 + s.duration * density * 1.124e-22) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsize hn) (by positivity)
    _ ≤ _ := by linarith only [hcap]

/-- Volume floor for the exact N-220 wall. The physical-volume calibration is supplied
after angular integration of `ShapedWallSize.radialVolume_average`. The pointwise wall
enclosures are the inputs of `ShapedWallSize.nominal_point_repeats`. -/
theorem nominal_volume_floor {ε wallH wallK minor vessel : ℝ} (hε : 0 < ε)
    (hh : wallH ≤ 110664958) (hk : wallK ≤ -140657966128602994357)
    (hr : 0 ≤ 1 + ε * wallH + ε ^ 2 * wallK) (hm : 0 ≤ minor)
    (hvolume : 2 * Real.pi ^ 2 * (⌈(1 / 2 ^ 37 : ℝ) / ε ^ 2⌉₊ : ℝ) * minor ^ 3 ≤ vessel) :
    2 * Real.pi ^ 2 * 1013916310 * minor ^ 3 ≤ vessel := by
  have hcounts := ShapedWallSize.nominal_point_repeats hε hh hk hr
  have hc : (1013916310 : ℝ) ≤ (⌈(1 / 2 ^ 37 : ℝ) / ε ^ 2⌉₊ : ℝ) := by exact_mod_cast hcounts
  apply le_trans _ hvolume
  gcongr

/-- Reference mass conversion for 5×10¹⁹ ions/m³ of each fuel. If the exact stock
requirement of `window_stock_required` holds at the nominal geometric floor, the
available kilograms must exceed the stated downward-rounded coefficients. The reference
conversion uses 5.00735675×10⁻²⁷ kg per ion and `minor` in metres. -/
theorem nominal_mass_floor {duration minor fraction initial allowed : ℝ}
    (ht : 0 ≤ duration) (hm : 0 ≤ minor) (hf : 0 ≤ fraction)
    (hcounts : fraction * (2 * Real.pi ^ 2 * 1013916310 * minor ^ 3) * 5e19 *
      (1 + duration * 5e19 * 1.124e-22) ≤ initial + allowed) :
    fraction * minor ^ 3 * (5010 + 28.15 * duration) ≤ 5.00735675e-27 * (initial + allowed) := by
  have hpi := pow_le_pow_left₀ (by norm_num : 0 ≤ (3.1415 : ℝ)) Real.pi_gt_d4.le 2
  have hp := mul_le_mul_of_nonneg_right hpi ht
  have hnum : 5010 + 28.15 * duration ≤
      5.00735675e-27 *
        (2 * Real.pi ^ 2 * 1013916310 * 5e19 * (1 + duration * 5e19 * 1.124e-22)) := by
    nlinarith only [hpi, hp, ht]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hnum (mul_nonneg hf (pow_nonneg hm 3))
    _ = 5.00735675e-27 * (fraction * (2 * Real.pi ^ 2 * 1013916310 * minor ^ 3) * 5e19 *
        (1 + duration * 5e19 * 1.124e-22)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcounts (by norm_num)

end PlasmaLean.Design.ShapedWallFuel
