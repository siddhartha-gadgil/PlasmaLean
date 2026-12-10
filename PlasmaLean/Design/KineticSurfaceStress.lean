/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.ProtectedPulsePerformance
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# Curvature and singular plasma current carriers

The measure can include species, momentum, surface position, pulse time and
a nonnegative test weight. The normal traction is the jump of the joint
bulk momentum flux. In a principal frame a carrier contributes
`γm (k₁ v₁² + k₂ v₂²)` to that jump. See note N-347 for the weak
momentum equation giving this expression on a fixed surface.
-/

public section
noncomputable section

namespace PlasmaLean.Design.KineticSurfaceStress

open MeasureTheory Contract Filter
open scoped Topology

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

/-- The vanishing double-normal stress forces massive carriers to be tangent.
The same implication also tests either principal direction of a tangent stress. -/
theorem zero_velocity_of_zero_stress {mass velocity : X → ℝ}
    (massive : ∀ᵐ x ∂ν, 0 < mass x)
    (finite : Integrable (fun x => mass x * velocity x ^ 2) ν)
    (zero : (∫ x, mass x * velocity x ^ 2 ∂ν) = 0) :
    ∀ᵐ x ∂ν, velocity x = 0 := by
  have pos : ∀ᵐ x ∂ν, 0 ≤ mass x * velocity x ^ 2 := by
    filter_upwards [massive] with x hx
    exact mul_nonneg hx.le (sq_nonneg _)
  have vanishes := (integral_eq_zero_iff_of_nonneg_ae pos finite).mp zero
  filter_upwards [massive, vanishes] with x hm hv
  change mass x * velocity x ^ 2 = 0 at hv
  have := (mul_eq_zero.mp hv).resolve_left hm.ne'
  exact sq_eq_zero_iff.mp this

/-- The normal contribution of a tangential derivative of a scalar test
weight vanishes when the carrier momentum is tangent. -/
theorem normal_test_product {p n dn : Fin 3 → ℝ} (φ dφ : ℝ)
    (tangent : ∑ i, p i * n i = 0) :
    ∑ i, p i * (dφ * n i + φ * dn i) = φ * ∑ i, p i * dn i := by
  simp only [Fin.sum_univ_three] at *
  linear_combination dφ * tangent

/-- Restricted second derivative at a farthest point from an interior point.
Use the outward shape operator Dn and the normal acceleration of a unit-speed
surface curve. -/
theorem curvature_at_support {radius curvature normalAccel : ℝ} (pos : 0 < radius)
    (maximum : 1 + radius * normalAccel ≤ 0) (unitCurve : normalAccel = -curvature) :
    1 / radius ≤ curvature := by
  apply (div_le_iff₀ pos).mpr
  rw [unitCurve] at maximum
  linarith only [maximum]

/-- A measured zero normal load on an elliptic patch forces every tangential
velocity projection used here, and therefore its charge current, to vanish.
Only one principal direction needs a strictly positive lower bound when the
tested current is projected into that direction. -/
theorem zero_current_of_balanced_load {mass charge v₁ v₂ k₁ k₂ : X → ℝ} {κ : ℝ}
    (massive : ∀ᵐ x ∂ν, 0 < mass x) (curved : 0 < κ)
    (principal : ∀ᵐ x ∂ν, κ ≤ k₁ x ∧ 0 ≤ k₂ x)
    (finite : Integrable (fun x => mass x * v₁ x ^ 2) ν)
    (loadFinite : Integrable (fun x => mass x * (k₁ x * v₁ x ^ 2 + k₂ x * v₂ x ^ 2)) ν)
    (matched : (∫ x, mass x * (k₁ x * v₁ x ^ 2 + k₂ x * v₂ x ^ 2) ∂ν) = 0) :
    (∫ x, charge x * v₁ x ∂ν) = 0 := by
  have bound : ∀ᵐ x ∂ν, κ * (mass x * v₁ x ^ 2) ≤
      mass x * (k₁ x * v₁ x ^ 2 + k₂ x * v₂ x ^ 2) := by
    filter_upwards [massive, principal] with x hm hk
    calc
      _ = mass x * (κ * v₁ x ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right hk.1 (sq_nonneg _))
          (mul_nonneg hk.2 (sq_nonneg _))) hm.le
  have upper := integral_mono_ae (finite.const_mul κ) loadFinite bound
  rw [integral_const_mul, matched] at upper
  have lower : 0 ≤ ∫ x, mass x * v₁ x ^ 2 ∂ν := by
    apply integral_nonneg_of_ae
    filter_upwards [massive] with x hm
    exact mul_nonneg hm.le (sq_nonneg _)
  have rest := zero_velocity_of_zero_stress massive finite
    (by nlinarith only [upper, lower, curved])
  calc
    _ = ∫ _ : X, (0 : ℝ) ∂ν := by
      apply integral_congr_ae
      filter_upwards [rest] with x hx
      simp [hx]
    _ = 0 := integral_zero _ _

/-- Exact integral Cauchy bound on a charge current using the reciprocal
relativistic mass. A finite upper bound using rest masses can replace it. -/
theorem current_sq_le_inventory_stress {mass charge velocity : X → ℝ}
    (massive : ∀ᵐ x ∂ν, 0 < mass x)
    (stress : Integrable (fun x => mass x * velocity x ^ 2) ν)
    (current : Integrable (fun x => charge x * velocity x) ν)
    (inventory : Integrable (fun x => charge x ^ 2 / mass x) ν)
    (pos : 0 < ∫ x, charge x ^ 2 / mass x ∂ν) :
    (∫ x, charge x * velocity x ∂ν) ^ 2 ≤
      (∫ x, charge x ^ 2 / mass x ∂ν) * ∫ x, mass x * velocity x ^ 2 ∂ν := by
  let t := (∫ x, charge x * velocity x ∂ν) / (∫ x, charge x ^ 2 / mass x ∂ν)
  have weighted : ∀ᵐ x ∂ν, 0 ≤ mass x * velocity x ^ 2 -
      (2 * t) * (charge x * velocity x) + t ^ 2 * (charge x ^ 2 / mass x) := by
    filter_upwards [massive] with x hm
    have h := div_nonneg (sq_nonneg (mass x * velocity x - t * charge x)) hm.le
    convert h using 1
    field_simp
    ring
  have h := integral_nonneg_of_ae weighted
  have left : Integrable (fun x => mass x * velocity x ^ 2 - (2 * t) * (charge x * velocity x)) ν :=
    stress.sub (current.const_mul (2 * t))
  rw [integral_add left (inventory.const_mul (t^2)),
    integral_sub stress (current.const_mul (2 * t)), integral_const_mul, integral_const_mul] at h
  dsimp [t] at h
  field_simp [pos.ne'] at h
  nlinarith only [h, pos]

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}

/-- The normal derivative of the signed-distance probe is one on the sheet;
all regular contributions are bounded by an integrable bulk function and
converge to zero off the sheet. Scalar force balance therefore excludes any
surface scalar pressure, including a singular measure on the interface. -/
theorem scalar_surface_pressure_zero {bulk : ℕ → Y → ℝ} {bound : Y → ℝ} {surface : ℝ}
    (measurable : ∀ j, AEStronglyMeasurable (bulk j) μ) (finite : Integrable bound μ)
    (dominated : ∀ j, ∀ᵐ y ∂μ, ‖bulk j y‖ ≤ bound y)
    (shrinking : ∀ᵐ y ∂μ, Tendsto (fun j => bulk j y) atTop (𝓝 0))
    (equilibrium : ∀ j, (∫ y, bulk j y ∂μ) + surface = 0) : surface = 0 := by
  have limit := tendsto_integral_of_dominated_convergence (f := fun _ : Y => (0 : ℝ))
    bound measurable finite dominated shrinking
  simp only [integral_zero] at limit
  have constant : (fun j => ∫ y, bulk j y ∂μ) = fun _ : ℕ => -surface := by
    funext j
    linarith only [equilibrium j]
  rw [constant] at limit
  have := tendsto_nhds_unique tendsto_const_nhds limit
  linarith

/-- C4 applied to the full raw pressure measure excludes a projected sheet
current even for an evolving or monokinetic population. The speed projected
on any unit direction has square at most the total squared speed. -/
theorem zero_current_of_full_scalar_trace {bulk : ℕ → Y → ℝ} {bound : Y → ℝ}
    {mass charge projected pressure : X → ℝ} (massive : ∀ᵐ x ∂ν, 0 < mass x)
    (stress : Integrable (fun x => mass x * projected x ^ 2) ν)
    (pressureFinite : Integrable pressure ν)
    (raw : ∀ᵐ x ∂ν, mass x * projected x ^ 2 ≤ 3 * pressure x)
    (measurable : ∀ j, AEStronglyMeasurable (bulk j) μ) (finite : Integrable bound μ)
    (dominated : ∀ j, ∀ᵐ y ∂μ, ‖bulk j y‖ ≤ bound y)
    (shrinking : ∀ᵐ y ∂μ, Tendsto (fun j => bulk j y) atTop (𝓝 0))
    (equilibrium : ∀ j, (∫ y, bulk j y ∂μ) + (∫ x, pressure x ∂ν) = 0) :
    (∫ x, charge x * projected x ∂ν) = 0 := by
  have hs := scalar_surface_pressure_zero measurable finite dominated shrinking equilibrium
  have bound := integral_mono_ae stress (pressureFinite.const_mul 3) raw
  rw [integral_const_mul, hs, mul_zero] at bound
  have nonneg : 0 ≤ ∫ x, mass x * projected x ^ 2 ∂ν := by
    apply integral_nonneg_of_ae
    filter_upwards [massive] with x hx
    exact mul_nonneg hx.le (sq_nonneg _)
  have rest := zero_velocity_of_zero_stress massive stress (le_antisymm bound nonneg)
  calc
    _ = ∫ _ : X, (0 : ℝ) ∂ν := by
      apply integral_congr_ae
      filter_upwards [rest] with x hx
      simp [hx]
    _ = 0 := integral_zero _ _

/-- A stationary combined stress has zero weak divergence against coordinate
tests on its compact support. If the integral of the regular bulk trace
difference is nonnegative, all three velocities of the singular phase population
vanish almost everywhere, even for anisotropic regular pressure. -/
theorem stationary_carriers_at_rest
    (bulkPos : Y → Fin 3 → ℝ) (sheetPos : X → Fin 3 → ℝ)
    (bulkRow : Y → Fin 3 → Fin 3 → ℝ) (mass : X → ℝ) (velocity : X → Fin 3 → ℝ)
    (massive : ∀ᵐ x ∂ν, 0 < mass x)
    (finite : ∀ j, Integrable (fun x => mass x * (velocity x j) ^ 2) ν)
    (bulkTrace : 0 ≤ ∑ j, ∫ y, bulkRow y j j ∂μ)
    (stationary : ∀ (j : Fin 3) (u : (Fin 3 → ℝ) → ℝ), Differentiable ℝ u →
      (∫ y, fderiv ℝ u (bulkPos y) (bulkRow y j) ∂μ) +
      (∫ x, mass x * velocity x j * fderiv ℝ u (sheetPos x) (velocity x) ∂ν) = 0) :
    ∀ᵐ x ∂ν, velocity x = 0 := by
  have pair (j : Fin 3) : (∫ y, bulkRow y j j ∂μ) +
      (∫ x, mass x * (velocity x j) ^ 2 ∂ν) = 0 := by
    have d (z : Fin 3 → ℝ) := (hasFDerivAt_apply (𝕜 := ℝ) j z).fderiv
    simpa only [d, ContinuousLinearMap.proj_apply, sq, mul_assoc] using
      stationary j (fun z => z j) (differentiable_apply j)
  have sum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => pair j)
  rw [Finset.sum_add_distrib, Finset.sum_const_zero] at sum
  have nonneg (j : Fin 3) : 0 ≤ ∫ x, mass x * (velocity x j) ^ 2 ∂ν := by
    apply integral_nonneg_of_ae
    filter_upwards [massive] with x hx
    exact mul_nonneg hx.le (sq_nonneg _)
  have totalZero : (∑ j, ∫ x, mass x * (velocity x j) ^ 2 ∂ν) = 0 := by
    linarith only [sum, bulkTrace, Finset.sum_nonneg (s := Finset.univ) (fun j _ => nonneg j)]
  have every (j : Fin 3) : ∀ᵐ x ∂ν, velocity x j = 0 :=
    zero_velocity_of_zero_stress massive (finite j)
      ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nonneg j)).mp totalZero j (Finset.mem_univ _))
  filter_upwards [ae_all_iff.mpr every] with x hx
  exact funext hx

/-- Even if the endpoint virials differ, a bound on their size and on total
areal susceptibility gives a quantitative upper duration. Here J is the
area integral of the prescribed surface-current magnitude. -/
theorem pulse_current_budget {T J Λ cap : ℝ} {virial : ℝ → ℝ}
    (pulse : 0 < T) (inventory : 0 < Λ)
    (cont : ContinuousOn virial (Set.Icc 0 T))
    (smooth : DifferentiableOn ℝ virial (Set.Ioo 0 T))
    (rate : ∀ t ∈ Set.Ioo 0 T, J ^ 2 ≤ Λ * deriv virial t)
    (initial : -cap ≤ virial 0) (finalBound : virial T ≤ cap) :
    J ^ 2 * T ≤ 2 * Λ * cap := by
  obtain ⟨t, ht, slope⟩ := exists_deriv_eq_slope virial pulse cont smooth
  have lower := rate t ht
  rw [slope, sub_zero] at lower
  have growth : J ^ 2 * T ≤ Λ * (virial T - virial 0) := by
    apply (le_div_iff₀ pulse).mp
    simpa only [mul_div_assoc] using lower
  have upper := mul_le_mul_of_nonneg_left (show virial T - virial 0 ≤ 2 * cap by
    linarith only [initial, finalBound]) inventory.le
  linarith only [growth, upper]

/-- The nominal limiting axial field is strictly separated from the guide. -/
theorem axial_gap {A z : ℝ} (wide : 0.68 ≤ A)
    (data : z ^ 2 * (1 + A ^ 2 / 6) ≤ 26.209) : z < 4.94 := by
  by_contra! h
  have ha : (0.68 : ℝ) ^ 2 ≤ A ^ 2 := by nlinarith
  have hz : (4.94 : ℝ) ^ 2 ≤ z ^ 2 := by nlinarith
  have hp := mul_le_mul hz (show (1 + (0.68 : ℝ) ^ 2 / 6) ≤ 1 + A ^ 2 / 6 by linarith)
    (by norm_num) (sq_nonneg z)
  linarith

/-- SI load bound in the strongly curved direction at any dilation. Its
current component has magnetic jump greater than 0.05 T; the undilated
principal curvature exceeds 0.35 per metre. -/
theorem shaped_load_floor {Λ dilation load current stress : ℝ}
    (inventory : 0 < Λ) (scale : 0 < dilation) (ampere : 0.05 / 0.000001257 < |current|)
    (moment : current ^ 2 ≤ Λ * stress) (curved : 0.35 * stress ≤ dilation * load) :
    550000000 / (dilation * Λ) < load := by
  have sq : (0.05 / 0.000001257 : ℝ) ^ 2 < |current| ^ 2 :=
    (sq_lt_sq₀ (by norm_num) (abs_nonneg _)).mpr ampere
  rw [sq_abs] at sq
  apply (div_lt_iff₀ (mul_pos scale inventory)).mpr
  have h := mul_le_mul_of_nonneg_right curved inventory.le
  nlinarith only [sq, moment, h]

/-- The native finite-pulse contract selects a common equilibrium and history.
Its measured phase population must supply the jump current on a surface
probe. Its actual normal traction must satisfy the independent equilibrium
load on that same probe. -/
theorem no_robust_sharp_sheet {D Θ E : Type*} {V : NNReal} (c : Bridge.DesignContracts D Θ E)
    (kinetics : D → Θ → E → PulseKinetics 1.5)
    (realizes : D → Θ → E → PulseHistory 1.5 → Prop)
    (design : D) (U : Set Θ) {θ : Θ} (member : θ ∈ U)
    (phase : E → PulseHistory 1.5 → Measure X)
    (mass charge v₁ v₂ k₁ k₂ : X → ℝ) {κ : ℝ} (curved : 0 < κ)
    (admissible : ∀ e h, realizes design θ e h →
      (∀ᵐ x ∂(phase e h), 0 < mass x) ∧ (∀ᵐ x ∂(phase e h), κ ≤ k₁ x ∧ 0 ≤ k₂ x) ∧
      Integrable (fun x => mass x * v₁ x ^ 2) (phase e h) ∧
      Integrable (fun x => mass x * (k₁ x * v₁ x ^ 2 + k₂ x * v₂ x ^ 2)) (phase e h))
    (ampere : ∀ e h, realizes design θ e h → (∫ x, charge x * v₁ x ∂(phase e h)) ≠ 0)
    (balance : ∀ e h, c.equilibrium design θ e → realizes design θ e h →
      (∫ x, mass x * (k₁ x * v₁ x ^ 2 + k₂ x * v₂ x ^ 2) ∂(phase e h)) = 0) :
    ¬ Bridge.RobustDesign (c.withFinitePulse (fun _ _ =>
      ProtectedPulsePerformance.operatingPoint V) kinetics realizes) design U := by
  intro robust
  obtain ⟨e, h, he, _, same, _, _, _⟩ :=
    (Bridge.DesignContracts.robust_withFinitePulse_iff c
      (fun _ _ => ProtectedPulsePerformance.operatingPoint V) kinetics realizes design U).mp
      robust θ member
  obtain ⟨hm, hk, hf, hl⟩ := admissible e h same
  exact ampere e h same (zero_current_of_balanced_load hm curved hk hf hl (balance e h he same))

end PlasmaLean.Design.KineticSurfaceStress
