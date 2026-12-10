/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Output targets and feasible durations for a finite fusion pulse

Energy is measured in joules, power in watts and time in seconds. The caller supplies the
maintenance proposition for the actual operating history, the fusion energy released, the two
absorbed input energies and the signed net electrical export for a complete cycle. Numerical
targets are positive and can be fixed independently of the evaluated pulse.

The flat-top specialization uses constant powers and a constant net thermal deficit. At positive
startup cost a gain target needs enough time to recover the initial investment. Positive thermal
deficit spends the initial stored-energy margin and limits duration. The resulting closed interval
is both necessary and sufficient for the scalar model.
-/

@[expose] public section
namespace PlasmaLean.Contract

/-- Alternative predeclared objectives for a maintained operating interval. -/
inductive PulseGoal where
  /-- Maintain the supplied temperature, wall and other operating requirements. -/
  | maintain
  /-- Produce at least the specified fusion energy in joules. -/
  | yield (target : ℝ) (positive : 0 < target)
  /-- Deliver at least the specified dimensionless fusion-to-absorbed-input ratio. -/
  | absorbedGain (target : ℝ) (positive : 0 < target)
  /-- Export at least the specified net electrical energy in joules per complete cycle. -/
  | netElectric (target : ℝ) (positive : 0 < target)

/-- Evaluate the selected objective on the actual energy accounts. Startup and sustaining input
are absorbed energies. Net electrical export is signed and already includes recirculation, dwell
and the cost of restoring the cycle's initial stores. -/
def PulseGoal.Met (goal : PulseGoal) (maintained : Prop)
    (fusionEnergy startupAbsorbed sustainingAbsorbed netElectricEnergy : ℝ) : Prop :=
  maintained ∧ match goal with
    | .maintain => True
    | .yield target _ => target ≤ fusionEnergy
    | .absorbedGain target _ =>
      0 ≤ startupAbsorbed ∧ 0 ≤ sustainingAbsorbed ∧ 0 < startupAbsorbed + sustainingAbsorbed ∧
        target * (startupAbsorbed + sustainingAbsorbed) ≤ fusionEnergy
    | .netElectric target _ => target ≤ netElectricEnergy

/-- Each output goal retains the operating history's maintenance requirement. -/
theorem PulseGoal.Met.maintained {goal : PulseGoal} {holds : Prop} {fusion start sustain net : ℝ}
    (h : goal.Met holds fusion start sustain net) : holds :=
  h.1

/-- Positive total absorbed input makes the cross-multiplied gain test the usual energy ratio. -/
theorem PulseGoal.met_absorbedGain_iff {target fusion start sustain net : ℝ} {holds : Prop}
    (hq : 0 < target) (hs : 0 ≤ start) (ha : 0 ≤ sustain) (hi : 0 < start + sustain) :
    (absorbedGain target hq).Met holds fusion start sustain net ↔
      holds ∧ target ≤ fusion / (start + sustain) := by
  simp [Met, hs, ha, hi, le_div_iff₀ hi]

/-- Zero absorbed energy cannot witness a finite measured gain ratio. -/
theorem PulseGoal.zero_input_rejects_gain {target fusion net : ℝ} (hq : 0 < target) :
    ¬ (absorbedGain target hq).Met True fusion 0 0 net := by
  simp [Met]

/-- A constant-power pulse with an initial thermal margin above a specified floor. Its signed
thermal deficit is the actual net loss rate, including all declared thermal sources and sinks. -/
structure FlatTopPulse where
  /-- Initial absorbed energy charged to the gain account, in joules. -/
  startupAbsorbed : ℝ
  /-- D–T fusion energy released per unit time, in watts. -/
  fusionPower : ℝ
  /-- Externally supplied sustaining power absorbed by the plasma, in watts. -/
  sustainingPower : ℝ
  /-- Stored thermal energy above the floor at the start of the flat top, in joules. -/
  thermalMargin : ℝ
  /-- Net thermal loss after heating, in watts. It is negative during net heating. -/
  thermalDeficit : ℝ
  startup_nonneg : 0 ≤ startupAbsorbed
  fusion_nonneg : 0 ≤ fusionPower
  sustaining_nonneg : 0 ≤ sustainingPower
  margin_nonneg : 0 ≤ thermalMargin

namespace FlatTopPulse

/-- A positive operating interval on which every prefix respects the scalar thermal floor. -/
def Maintains (p : FlatTopPulse) (duration : ℝ) : Prop :=
  0 < duration ∧ ∀ time, 0 ≤ time → time ≤ duration → p.thermalDeficit * time ≤ p.thermalMargin

/-- Evaluate an output goal using the actual constant powers integrated over the flat top.
The electrical cycle ledger is supplied independently. -/
def MeetsAt (p : FlatTopPulse) (goal : PulseGoal) (duration netElectricEnergy : ℝ) : Prop :=
  goal.Met (p.Maintains duration) (p.fusionPower * duration) p.startupAbsorbed
    (p.sustainingPower * duration) netElectricEnergy

/-- With nonnegative net losses the thermal margin reaches its smallest value at the endpoint. -/
theorem maintains_iff_endpoint (p : FlatTopPulse) {duration : ℝ} (hd : 0 ≤ p.thermalDeficit) :
    p.Maintains duration ↔ 0 < duration ∧ p.thermalDeficit * duration ≤ p.thermalMargin := by
  constructor
  · intro h
    exact ⟨h.1, h.2 duration h.1.le le_rfl⟩
  · rintro ⟨ht, h⟩
    exact ⟨ht, fun _ _ hu => (mul_le_mul_of_nonneg_left hu hd).trans h⟩

/-- Positive deficit bounds the duration from above in seconds. -/
theorem duration_le_of_maintains (p : FlatTopPulse) {duration : ℝ} (hd : 0 < p.thermalDeficit)
    (h : p.Maintains duration) : duration ≤ p.thermalMargin / p.thermalDeficit := by
  apply (le_div_iff₀ hd).2
  simpa [mul_comm] using ((p.maintains_iff_endpoint hd.le).1 h).2

/-- With positive startup cost, meeting a gain target requires the surplus over the recurring
gain charge to repay the target multiple of startup energy. -/
theorem meets_gain_iff_budget (p : FlatTopPulse) {target duration net : ℝ} (hq : 0 < target)
    (hs : 0 < p.startupAbsorbed) :
    p.MeetsAt (.absorbedGain target hq) duration net ↔
      p.Maintains duration ∧
        target * p.startupAbsorbed ≤ (p.fusionPower - target * p.sustainingPower) * duration := by
  constructor
  · rintro ⟨hm, _, _, _, hh⟩
    exact ⟨hm, by linarith only [hh]⟩
  · rintro ⟨hm, hh⟩
    have ha := mul_nonneg p.sustaining_nonneg hm.1.le
    exact ⟨hm, hs.le, ha, add_pos_of_pos_of_nonneg hs ha, by linarith only [hh]⟩

/-- The gain target implies a strictly positive recurring surplus when startup is positive. -/
theorem recurring_surplus_pos_of_gain (p : FlatTopPulse) {target duration net : ℝ}
    (hq : 0 < target) (hs : 0 < p.startupAbsorbed)
    (h : p.MeetsAt (.absorbedGain target hq) duration net) :
    0 < p.fusionPower - target * p.sustainingPower := by
  obtain ⟨hm, hbudget⟩ := (p.meets_gain_iff_budget hq hs).1 h
  by_contra! hn
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn hm.1.le))
    ((mul_pos hq hs).trans_le hbudget)

/-- Positive recurring surplus bounds the required gain-recovery duration from below. -/
theorem gain_duration_lower (p : FlatTopPulse) {target duration net : ℝ} (hq : 0 < target)
    (hs : 0 < p.startupAbsorbed) (h : p.MeetsAt (.absorbedGain target hq) duration net) :
    target * p.startupAbsorbed / (p.fusionPower - target * p.sustainingPower) ≤ duration := by
  apply (div_le_iff₀ (p.recurring_surplus_pos_of_gain hq hs h)).2
  simpa [mul_comm] using ((p.meets_gain_iff_budget hq hs).1 h).2

/-- Under positive recurring surplus and thermal deficit, a pulse meets the gain and scalar
thermal requirements exactly on the closed interval between the two physical duration bounds. -/
theorem gain_window_iff (p : FlatTopPulse) {target duration net : ℝ} (hq : 0 < target)
    (hs : 0 < p.startupAbsorbed) (hr : 0 < p.fusionPower - target * p.sustainingPower)
    (hd : 0 < p.thermalDeficit) :
    p.MeetsAt (.absorbedGain target hq) duration net ↔
      target * p.startupAbsorbed / (p.fusionPower - target * p.sustainingPower) ≤ duration ∧
        duration ≤ p.thermalMargin / p.thermalDeficit := by
  constructor
  · intro h
    exact ⟨p.gain_duration_lower hq hs h, p.duration_le_of_maintains hd h.1⟩
  · rintro ⟨hl, hu⟩
    have ht := (div_pos (mul_pos hq hs) hr).trans_le hl
    apply (p.meets_gain_iff_budget hq hs).2
    constructor
    · apply (p.maintains_iff_endpoint hd.le).2
      exact ⟨ht, by simpa [mul_comm] using (le_div_iff₀ hd).1 hu⟩
    · simpa [mul_comm] using (div_le_iff₀ hr).1 hl

/-- An operating duration exists precisely when the gain-recovery time fits inside the thermal
coasting time, including the case when the two endpoints coincide. -/
theorem exists_gain_iff (p : FlatTopPulse) {target net : ℝ} (hq : 0 < target)
    (hs : 0 < p.startupAbsorbed) (hr : 0 < p.fusionPower - target * p.sustainingPower)
    (hd : 0 < p.thermalDeficit) :
    (∃ duration, p.MeetsAt (.absorbedGain target hq) duration net) ↔
      target * p.startupAbsorbed / (p.fusionPower - target * p.sustainingPower) ≤
        p.thermalMargin / p.thermalDeficit := by
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨hl, hu⟩ := (p.gain_window_iff hq hs hr hd).1 h
    exact hl.trans hu
  · intro h
    exact ⟨_, (p.gain_window_iff hq hs hr hd).2 ⟨le_rfl, h⟩⟩

/-- An inadequate recurring surplus rules out every duration even with an arbitrarily large
initial thermal margin. -/
theorem no_gain_of_no_recurring_surplus (p : FlatTopPulse) {target net : ℝ} (hq : 0 < target)
    (hs : 0 < p.startupAbsorbed) (hr : p.fusionPower ≤ target * p.sustainingPower) :
    ¬ ∃ duration, p.MeetsAt (.absorbedGain target hq) duration net := by
  rintro ⟨_, h⟩
  exact (not_lt_of_ge (sub_nonpos.mpr hr)) (p.recurring_surplus_pos_of_gain hq hs h)

/-- Incompatible positive time bounds rule out every pulse on the specified flat top. -/
theorem no_gain_of_disjoint_window (p : FlatTopPulse) {target net : ℝ} (hq : 0 < target)
    (hs : 0 < p.startupAbsorbed) (hr : 0 < p.fusionPower - target * p.sustainingPower)
    (hd : 0 < p.thermalDeficit)
    (hgap : p.thermalMargin / p.thermalDeficit <
      target * p.startupAbsorbed / (p.fusionPower - target * p.sustainingPower)) :
    ¬ ∃ duration, p.MeetsAt (.absorbedGain target hq) duration net :=
  fun h => hgap.not_ge ((p.exists_gain_iff hq hs hr hd).1 h)

/-- A scalar fixture with 10 J startup, 6 W fusion, 1 W sustaining input and a 6 J margin
spent at 2 W. -/
def examplePulse : FlatTopPulse where
  startupAbsorbed := 10
  fusionPower := 6
  sustainingPower := 1
  thermalMargin := 6
  thermalDeficit := 2
  startup_nonneg := by norm_num
  fusion_nonneg := by norm_num
  sustaining_nonneg := by norm_num
  margin_nonneg := by norm_num

/-- The fixture reaches absorbed-energy breakeven precisely from 2 through 3 seconds. -/
theorem example_breakeven_window (duration : ℝ) :
    examplePulse.MeetsAt (.absorbedGain 1 (by norm_num)) duration 0 ↔
      2 ≤ duration ∧ duration ≤ 3 := by
  rw [examplePulse.gain_window_iff (by norm_num) (by norm_num [examplePulse])
    (by norm_num [examplePulse]) (by norm_num [examplePulse])]
  norm_num [examplePulse]

/-- The same pulse would take 5 seconds to attain gain two and exhausts the margin after 3. -/
theorem example_rejects_double_gain :
    ¬ ∃ duration, examplePulse.MeetsAt (.absorbedGain 2 (by norm_num)) duration 0 := by
  apply examplePulse.no_gain_of_disjoint_window <;> norm_num [examplePulse]

/-- A maintained interval can deliver a fusion-energy target while missing an electrical one. -/
theorem yield_and_electric_fixture :
    (PulseGoal.yield 10 (by norm_num)).Met True 12 3 4 (-1) ∧
    ¬ (PulseGoal.netElectric 1 (by norm_num)).Met True 12 3 4 (-1) := by
  norm_num [PulseGoal.Met]

end FlatTopPulse
end PlasmaLean.Contract
