/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnBoschNominal
public import PlasmaLean.Theory.Contract.FinitePulse

/-! # Rest-energy release and the fixed event unit -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

/-- Convert the Bosch mass coefficients in kg per twice the joule value of a keV
to rest energy in keV, using the exact SI speed of light. -/
def restEnergy (m : ℝ) : ℝ := 2*m*299792458^2

/-- D–T release in keV for the central masses used in the Bosch cells. -/
def Q : ℝ := restEnergy Bosch.D + restEnergy Bosch.Tm -
  (restEnergy Bosch.A + restEnergy Bosch.N)

/-- Rational enclosure for the central mass defect, without a neutron mass adjustment. -/
theorem Q_bounds : Q ∈ Ioo 17589.24788799 17589.247888 := by
  norm_num [Q,restEnergy,Bosch.D,Bosch.Tm,Bosch.A,Bosch.N]

/-- The calibrated event unit lies strictly below the central mass release. -/
theorem release_gap : Fusion.fusionEnergy < Q*Fusion.keV := by
  exact mul_lt_mul_of_pos_right (by linarith only [Q_bounds.1] : (17589:ℝ) < Q)
    (by norm_num [Fusion.keV])

/-- The fixed conversion between the reported release and fuel counts is invertible. -/
theorem event_unit_pos : 0 < Fusion.fusionEnergy := by
  norm_num [Fusion.fusionEnergy,Fusion.keV]

/-- Positivity of the literal mass-defect release. -/
theorem release_pos : 0 < Q*Fusion.keV := event_unit_pos.trans release_gap

variable {T : ℝ}

/-- Multiply an event-number rate by a chosen number of joules per event. -/
def eventPower (E : ℝ) (R : PulseRate T) : PulseRate T :=
  ⟨fun t => E*R.rate t,R.integrable.const_mul E⟩

/-- Exact cumulative energy on every prefix for a fixed event conversion. -/
theorem eventPower_total (E : ℝ) (R : PulseRate T) (t : ℝ) :
    (eventPower E R).total t = E*R.total t := by
  simp only [eventPower,PulseRate.total,intervalIntegral.integral_const_mul]

/-- Literal mass-defect release in watts, to be used in physical energy balances. -/
def physical (R : PulseRate T) : PulseRate T := eventPower (Q*Fusion.keV) R

/-- Calibrated event measurement in watts, to be used for the fixed contract. -/
def normalized (R : PulseRate T) : PulseRate T := eventPower Fusion.fusionEnergy R

/-- The rest of the physical power, counted only in the physical energy balance. -/
def surplus (R : PulseRate T) : PulseRate T := eventPower ((Q-17589)*Fusion.keV) R

/-- The accounting split is exact at every instant. -/
theorem split_rate (R : PulseRate T) (t : ℝ) :
    (physical R).rate t = (normalized R).rate t + (surplus R).rate t := by
  simp only [physical,normalized,surplus,eventPower,Fusion.fusionEnergy]
  ring

/-- The accounting split is exact on each prefix, including the initial endpoint. -/
theorem split_total (R : PulseRate T) (t : ℝ) :
    (physical R).total t = (normalized R).total t + (surplus R).total t := by
  simp only [physical,normalized,surplus,eventPower_total,Fusion.fusionEnergy]
  ring

/-- A positive burn always produces a strictly positive surplus. -/
theorem surplus_pos {R : PulseRate T} {t : ℝ} (hr : 0 < R.total t) :
    0 < (surplus R).total t := by
  rw [surplus,eventPower_total,sub_mul]
  exact mul_pos (sub_pos.mpr release_gap) hr

/-- Exactly one ion of each fuel species per event and no electron loss. -/
def consumed (i : PulseSpecies) (n : ℝ) : ℝ := match i with
  | .electron => 0
  | _ => n

/-- The calibrated signal recovers the actual species counts. -/
theorem normalized_count (R : PulseRate T) (t : ℝ) (i : PulseSpecies) :
    i.burned ((normalized R).total t) = consumed i (R.total t) := by
  rw [normalized,eventPower_total]
  cases i <;> simp only [PulseSpecies.burned,consumed,mul_div_cancel_left₀ _ event_unit_pos.ne']

/-- Applying the fixed count conversion to literal release strictly overcounts each fuel
as soon as the cumulative event count is positive. -/
theorem physical_overcount {R : PulseRate T} {t : ℝ} (p : 0 < R.total t) :
    R.total t < PulseSpecies.deuterium.burned ((physical R).total t) ∧
    R.total t < PulseSpecies.tritium.burned ((physical R).total t) := by
  have u : R.total t < (physical R).total t / Fusion.fusionEnergy := by
    rw [lt_div_iff₀ event_unit_pos,physical,eventPower_total,mul_comm (R.total t)]
    exact mul_lt_mul_of_pos_right release_gap p
  exact ⟨u,u⟩

/-- The alpha allowance remains exactly 3500 keV per event. -/
theorem normalized_alpha (R : PulseRate T) (t : ℝ) :
    Fusion.alphaEnergy/Fusion.fusionEnergy*(normalized R).total t =
      3500*Fusion.keV*R.total t := by
  rw [normalized,eventPower_total,← mul_assoc,div_mul_cancel₀ _ event_unit_pos.ne']
  rfl

/-- Equivalent credit as a fraction of the physical release. -/
theorem physical_alpha (R : PulseRate T) (t : ℝ) :
    3500/Q*(physical R).total t = 3500*Fusion.keV*R.total t := by
  have q : 0 < Q := by linarith only [Q_bounds.1]
  rw [physical,eventPower_total,← mul_assoc,← mul_assoc,div_mul_cancel₀ _ q.ne']

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
