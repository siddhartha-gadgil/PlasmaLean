/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphChargeBudget

/-! # Integrated D–T charge residual on every pulse prefix -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Flights
open Set Fields MeasureTheory Liouville Contract
open scoped Interval

/-- Signed number flux in elementary charges per unit time, positive outward. -/
def chargeRate {H : ℝ} (p : PulseSpecies → PulseRate H) : PulseRate H where
  rate t := (p .deuterium).rate t + (p .tritium).rate t - (p .electron).rate t
  integrable := ((p .deuterium).integrable.add (p .tritium).integrable).sub
    (p .electron).integrable

/-- Integration preserves the three signed contributions to the flux. -/
theorem chargeRate_total {H t : ℝ} (p : PulseSpecies → PulseRate H) (ht : t ∈ Icc 0 H) :
    (chargeRate p).total t =
      (p .deuterium).total t + (p .tritium).total t - (p .electron).total t := by
  have h (i : PulseSpecies) := (p i).intervalIntegrable_prefix ht
  simp only [PulseRate.total, chargeRate,
    intervalIntegral.integral_sub ((h .deuterium).add (h .tritium)) (h .electron),
    intervalIntegral.integral_add (h .deuterium) (h .tritium)]

/-- Initially neutral normalized Maxwellians give a signed charge ledger. On every
prefix its residual is bounded by one loss allowance, since each sign of charge
separately loses between zero and that allowance. This does not impose an
instantaneous ambipolarity closure. -/
theorem charge_budget {φ : PulseSpecies → ℝ → Phase → Phase}
    {U S : PulseSpecies → Set Space} {D : Set Space} {h β ρ : PulseSpecies → ℝ}
    {δ H A : ℝ} (w : ∀ i, ThermalHistory (φ i) (U i) (S i) (h i) (β i) δ H)
    (pb : ∀ i, 0 < β i) (pH : 0 ≤ H) (pρ : ∀ i, 0 ≤ ρ i)
    (neutral : ρ .deuterium + ρ .tritium = ρ .electron)
    (sub : ∀ i, D ⊆ S i) (md : MeasurableSet D) (pa : 0 ≤ A) (shell : LinearLayer D A) :
    ∃ b : ∀ i, FlightBudget (φ i) (U i) D false (h i) (β i) δ H (ρ i),
      ∀ t ∈ Icc 0 H,
        let r := (chargeRate (fun i => (b i).outward)).total t
        r = (b .electron).live t - ((b .deuterium).live t + (b .tritium).live t) ∧
        |r| ≤ δ * (ρ .electron * volume.real D) := by
  let b := fun i => Classical.choice ((w i).pulse_budget false (pb i) pH (pρ i) (sub i) md pa shell)
  refine ⟨b, fun t ht => ?_⟩
  dsimp only
  rw [chargeRate_total _ ht]
  have eq : ρ .deuterium * volume.real D + ρ .tritium * volume.real D =
      ρ .electron * volume.real D := by rw [← add_mul, neutral]
  constructor
  · rw [(b .deuterium).balance t ht, (b .tritium).balance t ht, (b .electron).balance t ht,
      (b .deuterium).init, (b .tritium).init, (b .electron).init]
    linarith only [eq]
  · obtain ⟨d₀,d⟩ := (b .deuterium).bounds t ht
    obtain ⟨t₀,tr⟩ := (b .tritium).bounds t ht
    obtain ⟨e₀,e⟩ := (b .electron).bounds t ht
    have ion := add_le_add d tr
    rw [← mul_add, eq] at ion
    exact abs_le.mpr ⟨by linarith only [d₀,t₀,e], by linarith only [ion,e₀]⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Flights
