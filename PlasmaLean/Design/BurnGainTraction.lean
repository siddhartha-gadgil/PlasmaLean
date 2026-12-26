/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.PressureEnergyRigidity
public import PlasmaLean.Design.ProtectedPulsePerformance

/-! # Full-startup fusion gain and the wall traction of a relativistic gas

All extensive quantities can be divided by the same vessel volume. The
two static endpoint virials and the charged-plus-field energy ledger
eliminate the magnetic energy exactly, even for different endpoint fields.
-/

public section
noncomputable section
namespace PlasmaLean.Design.BurnGainTraction
open MeasureTheory Contract

/-- The relativistic stress trace minus kinetic energy at one momentum
is a nonnegative defect, with no angular hypothesis. -/
theorem trace_defect {K m trace : ℝ} (mass : 0 < m) (energy : 0 ≤ K)
    (shell : trace * (K + m) = K * (K + 2 * m)) :
    trace - K = K * m / (K + m) ∧ 0 ≤ trace - K := by
  have pos : 0 < K + m := by linarith
  have h : trace - K = K * m / (K + m) := by
    apply (eq_div_iff pos.ne').mpr
    nlinarith only [shell]
  exact ⟨h, h ▸ div_nonneg (mul_nonneg energy mass.le) pos.le⟩

/-- In a closed conducting vessel the magnetic energy cancels between
the weak static virial and the physical particle-plus-field ledger. -/
theorem endpoint_identity {p₀ p₁ U₀ U₁ B₀ B₁ W₀ W₁ E₀ E₁ retained outlet : ℝ}
    (launch : W₀ = 3 * p₀ + B₀) (gate : W₁ = 3 * p₁ + B₁)
    (ledger : U₁ + B₁ + E₁ + outlet = U₀ + B₀ + E₀ + retained) :
    W₁ - W₀ + (E₁ - E₀) + outlet =
      retained + (3 * p₁ - U₁) - (3 * p₀ - U₀) := by linarith

/-- Full-startup gain supplies a lower bound on retained kinetic energy
using the same event count for released and retained energy (keV). -/
theorem retained_floor {Y full startup U retained : ℝ}
    (release : full = 17589 * Y) (goal : 1.69 * startup ≤ full)
    (billed : U ≤ startup) (events : 3020 * Y ≤ retained) :
    (1.69 * 3020 / 17589) * U ≤ retained := by linarith

/-- Priced gain and the endpoint stress measurements jointly bound the
initial inventory of the trace-minus-energy defect. -/
theorem traction_floor {work electric outlet U₀ p₀ defect₁ retained : ℝ}
    (identity : work + electric + outlet = retained + defect₁ - (3 * p₀ - U₀))
    (positive : 0 ≤ defect₁) (gain : (1.69 * 3020 / 17589) * U₀ ≤ retained) :
    (1 + 1.69 * 3020 / 17589) * U₀ - 3 * p₀ ≤ work + electric + outlet := by
  linarith

/-- A pressure-bearing shell covering a measurable part of the vessel,
with no restriction on its shape or on how many components it has. -/
theorem inventory_from_volume {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A : Set Ω} (hA : MeasurableSet A)
    (U : Ω → ℝ) (hU : Integrable U μ) {p : ℝ} (positive : 0 ≤ p)
    (floor : ∀ᵐ x ∂μ, 1.5 * p + A.indicator (fun _ => 1.496 * p) x ≤ U x)
    (share : 0.56 ≤ μ.real A) : 2.33776 * p ≤ ∫ x, U x ∂μ := by
  have hi : Integrable (A.indicator (fun _ => 1.496 * p)) μ :=
    (integrable_const (1.496 * p)).indicator hA
  have bound := integral_mono_ae ((integrable_const (1.5 * p)).add hi) hU floor
  change (∫ x, 1.5 * p + A.indicator (fun _ => 1.496 * p) x ∂μ) ≤ ∫ x, U x ∂μ at bound
  rw [integral_add (integrable_const (1.5 * p)) hi, integral_indicator hA,
    setIntegral_const, integral_const] at bound
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul] at bound
  change 0.56 ≤ (μ A).toReal at share
  nlinarith only [bound, mul_nonneg positive (sub_nonneg.mpr share)]

/-- Actual toroidal volume fraction if all lower-energy preparation
is inside minor radius 0.661 and the vessel contains the 0.999 torus. -/
theorem broad_buffer_share {V₁ V low : ℝ} (positive : 0 < V₁)
    (vessel : 0.999 ^ 2 * V₁ ≤ V) (inside : low ≤ 0.661 ^ 2 * V₁) :
    0.562 < (V - low) / V := by
  have pos : 0 < V := by linarith
  apply (lt_div_iff₀ pos).mpr
  linarith

/-- Physical numbers in Pa when energy and traction are divided by volume. -/
theorem nominal_work_floor {U work electric outlet : ℝ}
    (inventory : 2.33776 * 480652.9902 ≤ U)
    (budget : (1 + 1.69 * 3020 / 17589) * U - 3 * 480652.9902 ≤ work + electric + outlet) :
    7742 < work + electric + outlet := by linarith

/-- A small measured traction change transfers the remaining requirement
to the RMS electric field in a closed, initially field-free electric state. -/
theorem electric_alternative {work electric rms ε : ℝ} (need : 7742 < work + electric)
    (wall : work ≤ 5000) (energy : electric = ε * rms ^ 2 / 2)
    (positive : 0 ≤ rms) (perm : ε ≤ 8.855e-12) : 2.48e7 < rms := by
  have bound := mul_le_mul_of_nonneg_right perm (sq_nonneg rms)
  by_contra! small
  have h := (sq_le_sq₀ positive (by norm_num : (0 : ℝ) ≤ 2.48e7)).mpr small
  nlinarith only [need,wall,energy,bound,h]

/-- In the harmonic guide at zero electric field the two pressures are
constant on connected gas. The unmeasured ash pressure has a lower price. -/
theorem hidden_pressure {measured ash p : ℝ}
    (gate : 7742 < 3 * (p - 480652.9902))
    (parts : p ≤ measured + ash)
    (thermometry : measured ≤ 3.01e22 * 100 * 1.602176634e-19) :
    978 < ash := by linarith

/-- Maximum possible absorbed gain for the capped harmonic endpoint.
The charged pressure ceiling includes any unmeasured species. -/
theorem harmonic_gain_ceiling {Y U startup gate gain : ℝ}
    (energy : U + 3020 * Y ≤ 3 * gate) (cold : gate ≤ 482270)
    (rich : 2.33776 * 480652.9902 ≤ U) (billed : U ≤ startup)
    (release : gain * startup ≤ 17589 * Y) : gain < 1.676 := by
  by_contra! large
  have h := mul_nonneg (sub_nonneg.mpr large) (show 0 ≤ startup by linarith)
  nlinarith only [energy,cold,rich,billed,release,h]

end PlasmaLean.Design.BurnGainTraction
