/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.KAM.StripAlgebra
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# Two magnetic differential equations for a warped pressure layer

At each successive transverse order, force balance prescribes the
contraction of a closed surface one-form with the straightened field
(ω,1). Its meridional period is held fixed. After solving for that form,
the equation for normal spacing has a two-dimensional divergence as
forcing. Both solves below are in the analytic Fourier algebra on the
marked torus. They concern the angle variables at a single transverse
order, without any estimate of convergence in the transverse variable.
-/

public section
namespace PlasmaLean.Equilibrium.WarpedPressureJet

open PlasmaLean.Theory.KAM
open MeasureTheory Set

/-- Prescribe arbitrary force data, impose zero meridional period on the
new covector, and solve exactly. Only its toroidal period can absorb the
zero mode. The factor of 2π for physical periods is suppressed. -/
theorem closed_force_coefficient {ω γ : ℝ} (hD : Diophantine ω γ 1) (hγ : 0 < γ)
    (force : FA) (hf : Ana force) :
    ∃ a b : FA, Ana a ∧ Ana b ∧
      dS 1 0 b = dS 0 1 a ∧ (ω : ℂ) • a + b = force ∧
      avg a = 0 ∧ avg b = avg force := by
  let C := algebraMap ℂ FA (avg force)
  let ψ := coh ω (force - C)
  have hC : Ana C := Ana.algebraMap _
  have hψ : Ana ψ := (Ana.coh hD hγ (hf.sub hC)).1
  have hsource : avg (force - C) = 0 := by simp [C]
  have solve : dS ω 1 ψ = force - C := dS_coh hD hγ (hf.sub hC) hsource
  refine ⟨dS 1 0 ψ, dS 0 1 ψ + C, hψ.d _ _, (hψ.d _ _).add hC, ?_, ?_, by simp, ?_⟩
  · rw [dS_add _ _ (hψ.d _ _) hC, dS_algebraMap, add_zero]
    exact dS_dS_comm 1 0 0 1 hψ
  · rw [← add_assoc, ← dS_smul_symbol 1 0 (ω : ℂ) hψ, ← dS_add_symbol _ _ _ _ hψ]
    simp only [mul_one, mul_zero, add_zero, zero_add]
    rw [solve]
    abel
  · simp [C]

/-- The logarithmic spacing correction has zero mean and removes the
divergence of the two known analytic flux coefficients. These are evaluated
after computing the closed force covector at the same order. -/
theorem normal_spacing_coefficient {ω γ : ℝ} (hD : Diophantine ω γ 1) (hγ : 0 < γ)
    (x y : FA) (hx : Ana x) (hy : Ana y) :
    ∃ v : FA, Ana v ∧ avg v = 0 ∧ dS ω 1 v + (dS 1 0 x + dS 0 1 y) = 0 := by
  let rhs := -(dS 1 0 x + dS 0 1 y)
  have hrhs : Ana rhs := ((hx.d _ _).add (hy.d _ _)).neg
  have hz : avg rhs = 0 := by simp [rhs]
  refine ⟨coh ω rhs, (Ana.coh hD hγ hrhs).1, avg_coh _ _, ?_⟩
  rw [dS_coh hD hγ hrhs hz]
  exact neg_add_cancel _

/-- A straightened flux form determines the rotation of every field line.
The bounded periodic primitive can contribute only a bounded angular
error over an arbitrary number of turns. -/
theorem bounded_poloidal_shift {A D θ φ change bound : ℝ} (hA : 0 < A)
    (hf : A * θ = D * φ + change) (hp : |change| ≤ bound) :
    |θ - (D / A) * φ| ≤ bound / A := by
  have heq : θ - (D / A) * φ = change / A := by
    field_simp [hA.ne']
    linarith only [hf]
  rw [heq, abs_div, abs_of_pos hA]
  exact div_le_div_of_nonneg_right hp hA.le

/-- Anchor the inner circulation to a closed guide. On an outer homologous loop,
the tangential error integrated along that loop equals μ₀ times the ribbon current.
A pointwise field-change ceiling can support only a proportional pressure drop.
Here speed is the physical speed of any parametrization of the outer longitude. -/
theorem guide_trace_change {μ R B drop ribbon δ : ℝ} (hμ : 0 ≤ μ)
    (error speed : ℝ → ℝ) (he : IntervalIntegrable error volume 0 1)
    (hs : IntervalIntegrable speed volume 0 1)
    (trace : ∀ t ∈ Icc (0 : ℝ) 1, error t ≤ δ * speed t)
    (circulation : ∫ t in (0 : ℝ)..1, error t = μ * ribbon)
    (demand : (2 * Real.pi * R / B) * drop ≤ ribbon) :
    μ * ((2 * Real.pi * R / B) * drop) ≤ δ * ∫ t in (0 : ℝ)..1, speed t := by
  have h := intervalIntegral.integral_mono_on zero_le_one he (hs.const_mul δ) trace
  rw [circulation, intervalIntegral.integral_const_mul] at h
  exact (mul_le_mul_of_nonneg_left demand hμ).trans h

/-- A loop of length at most 1.1 times the circumference at the minimum radius.
With a 5 T ceiling and 320 kPa drop, a field agreeing with the guide at the inner
end must change by more than 0.073 T at the outer end. SI μ₀ ≥ 1.256 × 10⁻⁶. -/
theorem nominal_trace_change {μ R B drop δ length : ℝ}
    (hμ : 0.000001256 ≤ μ) (hR : 0 < R) (hB : 0 < B) (hBmax : B ≤ 5)
    (hp : 320000 ≤ drop) (hδ : 0 ≤ δ) (hl : length ≤ 1.1 * (2 * Real.pi * R))
    (demand : μ * ((2 * Real.pi * R / B) * drop) ≤ δ * length) :
    0.073 < δ := by
  have circumference : 0 < 2 * Real.pi * R := by positivity
  have d : (μ * drop / B) * (2 * Real.pi * R) ≤ (δ * 1.1) * (2 * Real.pi * R) := by
    calc
      _ = μ * ((2 * Real.pi * R / B) * drop) := by ring
      _ ≤ δ * length := demand
      _ ≤ _ := (mul_le_mul_of_nonneg_left hl hδ).trans_eq (by ring)
  have need := (div_le_iff₀ hB).mp (le_of_mul_le_mul_right d circumference)
  have low : (0.000001256 : ℝ) * 320000 ≤ μ * drop := by gcongr
  have high : δ * 1.1 * B ≤ δ * 1.1 * 5 := by gcongr
  linarith only [low, need, high]

/-- A positive pressure drop increases the outer circulation. An upper bound
on the *total* field along an outer longitude therefore tests the available
field headroom, even when the outer period can change freely. -/
theorem outer_field_headroom {μ radial B drop ribbon guide allowance : ℝ}
    (hμ : 0 ≤ μ) (hB : 0 < B)
    (tangent speed : ℝ → ℝ) (ht : IntervalIntegrable tangent volume 0 1)
    (hs : IntervalIntegrable speed volume 0 1)
    (ceiling : ∀ t ∈ Icc (0 : ℝ) 1, tangent t ≤ B * speed t)
    (circulation : ∫ t in (0 : ℝ)..1, tangent t = guide + μ * ribbon)
    (demand : radial / B * drop ≤ ribbon + allowance) :
    μ * drop * radial ≤ B * (B * (∫ t in (0 : ℝ)..1, speed t) - guide) +
      μ * B * allowance := by
  have bound := intervalIntegral.integral_mono_on zero_le_one ht (hs.const_mul B) ceiling
  rw [circulation, intervalIntegral.integral_const_mul] at bound
  have hd : μ * drop * radial / B ≤ μ * (ribbon + allowance) := by
    convert mul_le_mul_of_nonneg_left demand hμ using 1
    ring
  have slack : μ * ribbon ≤ B * (∫ t in (0 : ℝ)..1, speed t) - guide := by
    linarith only [bound]
  rw [mul_add] at hd
  have sum : μ * drop * radial / B ≤
      B * (∫ t in (0 : ℝ)..1, speed t) - guide + μ * allowance := by
    linarith only [hd, slack]
  have room := (div_le_iff₀ hB).mp sum
  linarith only [room]

/-- Anchor at the 5 T guide, with reference-axis circumference C. Even a
5.05 T ceiling fails at 320 kPa once the physical radius and outer longitude
length agree with the reference circumference to the specified half percent.
The argument uses the signed pressure rise and makes no annular flux assumption. -/
theorem excludes_five_point_zero_five {μ drop C radial length : ℝ} (hC : 0 < C)
    (hμ : 0.000001256 ≤ μ) (hp : 320000 ≤ drop)
    (radius : 0.995 * C ≤ radial) (short : length ≤ 1.005 * C)
    (room : μ * drop * radial ≤ 5.05 * (5.05 * length - 5 * C)) : False := by
  have low : (0.000001256 : ℝ) * 320000 * (0.995 * C) ≤ μ * drop * radial := by
    gcongr
  linarith only [low, room, short, hC]

/-- If enclosed toroidal current may vary, the signed integrated force balance
allows an additional current term. The field ceiling and length bound still
require more than 70 trillion amperes in the current-times-transform allowance
at an axis circumference of at least 25.1 billion metres. -/
theorem nominal_current_allowance {μ drop C radial length allowance : ℝ}
    (hC : 25100000000 ≤ C) (hμ : 0.000001256 ≤ μ) (hμmax : μ ≤ 0.000001257)
    (hp : 320000 ≤ drop) (radius : 0.995 * C ≤ radial) (short : length ≤ 1.005 * C)
    (ha : 0 ≤ allowance)
    (room : μ * drop * radial ≤ 5.05 * (5.05 * length - 5 * C) + μ * 5.05 * allowance) :
    70000000000000 < allowance := by
  have hpos : 0 ≤ C := by linarith
  have low : (0.000001256 : ℝ) * 320000 * (0.995 * C) ≤ μ * drop * radial := by
    gcongr
  have high : μ * 5.05 * allowance ≤ 0.000001257 * 5.05 * allowance := by gcongr
  linarith only [low, room, high, short, hC]

end PlasmaLean.Equilibrium.WarpedPressureJet
