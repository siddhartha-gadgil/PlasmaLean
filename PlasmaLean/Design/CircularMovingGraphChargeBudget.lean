/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphThermalWindow
public import PlasmaLean.Theory.Contract.FinitePulse

/-! # Maxwellian inventories in the finite pulse contract -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Flights
open Set Fields MeasureTheory Liouville Contract
open scoped Interval

/-- A live inventory and its signed outward rate, with no fueling or burn.
The normalization fixes the initial density even when the thermal widths differ. -/
structure FlightBudget (φ : ℝ → Phase → Phase) (U D : Set Space) (en : Bool)
    (h β δ H ρ : ℝ) where
  live : ℝ → ℝ
  outward : PulseRate H
  actual : ∀ (n : ℕ) t, t ∈ Icc 0 h →
    live (n*h+t) = (ρ / (velocityLaw β en).real univ) *
      (forwardMass φ U h n t β en D).toReal
  init : live 0 = ρ * volume.real D
  balance : ∀ t ∈ Icc 0 H, outward.total t = live 0 - live t
  bounds : ∀ t ∈ Icc 0 H, outward.total t ∈ Icc 0 (δ * (ρ * volume.real D))

/-- Transfer the signed particle or energy inventory to an integrable pulse rate.
For the energy weight, ρ specifies the initial kinetic energy per unit volume. -/
theorem ThermalHistory.pulse_budget {φ : ℝ → Phase → Phase} {U S D : Set Space}
    {h β δ H ρ A : ℝ} (w : ThermalHistory φ U S h β δ H) (en : Bool)
    (pb : 0 < β) (pH : 0 ≤ H) (pρ : 0 ≤ ρ)
    (sub : D ⊆ S) (md : MeasurableSet D) (pa : 0 ≤ A) (shell : LinearLayer D A) :
    Nonempty (FlightBudget φ U D en h β δ H ρ) := by
  obtain ⟨g,rep,_,init,rate⟩ := w.balance en sub md pa shell
  let c := ρ / (velocityLaw β en).real univ
  have pv := (velocity_total pb en).2
  have pc : 0 ≤ c := div_nonneg pρ pv.le
  have start : c * g 0 = ρ * volume.real D := by
    have eq := velocity_rectangle β en md MeasurableSet.univ
    simp only [preimage_univ,inter_univ] at eq
    rw [init, measureReal_def, show ensemble _ (loc ⁻¹' D) = _ from eq, ENNReal.toReal_mul]
    change ρ / (velocityLaw β en).real univ * (volume.real D * (velocityLaw β en).real univ) = _
    field_simp
  refine ⟨fun t => c * g t, ⟨fun t => c * -deriv g t,
    (rate H ⟨pH,le_rfl⟩).1.const_mul c⟩, fun n t ht => congrArg (c * ·) (rep n t ht), start, ?_, ?_⟩
  · intro t ht
    simp only [PulseRate.total, intervalIntegral.integral_const_mul, (rate t ht).2.1, mul_sub]
  · intro t ht
    have b := (rate t ht).2.2
    simp only [PulseRate.total, intervalIntegral.integral_const_mul]
    refine ⟨mul_nonneg pc b.1, (mul_le_mul_of_nonneg_left b.2 pc).trans ?_⟩
    rw [← start, mul_left_comm]

end PlasmaLean.Circular.Construction.Flow.Persist.Flights
