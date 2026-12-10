/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.ConcentricPressureBand
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Pressure profiles on warped closed toroidal leaves

On a regular pressure band the physical normal balance can be written without
dividing by the poloidal flux derivative. Five poloidal samples determine the
flux and pressure slopes on the elliptic warped leaves. The final tests also
cover separated nonpolynomial shapes and give a nonlinear local comparator.
-/

public section
noncomputable section
namespace PlasmaLean.Design.WarpedPressureProfile

open Set
open scoped Topology

/-- The physical normal residual multiplied by the positive major radius.
Here u=(R²-R₀²)/(2R₀), g=(A u²+b Z²)/2, F=λ, dF=λ', K=I I', M=μP'. -/
def ellipticResidual (R₀ A b g F dF K M u : ℝ) : ℝ :=
  F * dF * (2 * b * g * R₀ + (A ^ 2 - A * b) * R₀ * u ^ 2 + 2 * A ^ 2 * u ^ 3) +
  F ^ 2 * ((A + b) * R₀ + 2 * A * u) + R₀ * K + M * (R₀ ^ 3 + 2 * R₀ ^ 2 * u)

/-- Five readings on one regular leaf recover all coefficients. This includes
F=0, where the conventional flux-derivative division would be invalid. -/
theorem elliptic_leaf_classification {R₀ A b g F dF K M s : ℝ}
    (hR : 0 < R₀) (hA : 0 < A) (hs : 0 < s)
    (equation : ∀ u ∈ Icc (-s) s, ellipticResidual R₀ A b g F dF K M u = 0) :
    F * dF = 0 ∧ M * R₀ ^ 2 = -A * F ^ 2 ∧ K = -b * F ^ 2 := by
  have hplus := equation s ⟨by linarith, le_rfl⟩
  have hminus := equation (-s) ⟨le_rfl, by linarith⟩
  have hp := equation (s / 2) ⟨by linarith, by linarith⟩
  have hm := equation (-(s / 2)) ⟨by linarith, by linarith⟩
  have hz := equation 0 ⟨by linarith, hs.le⟩
  unfold ellipticResidual at hplus hminus hp hm hz
  have hc : (3 * A ^ 2 * s ^ 3) * (F * dF) = 0 := by
    linear_combination hplus - hminus - 2 * hp + 2 * hm
  have flat := (mul_eq_zero.mp hc).resolve_left (by positivity)
  simp only [flat, zero_mul, zero_add] at hplus hminus hz
  have hl : (4 * s) * (M * R₀ ^ 2 + A * F ^ 2) = 0 := by
    linear_combination hplus - hminus
  have hp' := (mul_eq_zero.mp hl).resolve_left (by positivity)
  have hi : R₀ * (K + b * F ^ 2) = 0 := by linear_combination hz - R₀ * hp'
  exact ⟨flat, by linarith only [hp'], by linarith only [(mul_eq_zero.mp hi).resolve_left hR.ne']⟩

/-- Conversely all three coefficient laws suffice on the entire leaf. -/
theorem elliptic_leaf_suffices {R₀ A b g F dF K M : ℝ} (flat : F * dF = 0)
    (hP : M * R₀ ^ 2 = -A * F ^ 2) (hI : K = -b * F ^ 2) (u : ℝ) :
    ellipticResidual R₀ A b g F dF K M u = 0 := by
  unfold ellipticResidual
  rw [flat, hI]
  linear_combination (R₀ + 2 * u) * hP

/-- A purely toroidal field at even one otherwise active elliptic leaf cannot
support a nonzero pressure slope there. -/
theorem poloidal_flux_required {R₀ A F M : ℝ} (hR : 0 < R₀)
    (slope : M * R₀ ^ 2 = -A * F ^ 2) (active : M ≠ 0) : F ≠ 0 := by
  intro zeroF
  have h : M * R₀ ^ 2 = 0 := by simpa [zeroF] using slope
  exact active ((mul_eq_zero.mp h).resolve_right (by positivity))

/-- A vanishing product λ λ' on an open segment makes λ² constant up to
its endpoints, without any sign choice for the flux. -/
theorem squared_flux_constant {F dF : ℝ → ℝ} {x y : ℝ} (hxy : x < y)
    (cont : ContinuousOn F (Icc x y))
    (der : ∀ g ∈ Ioo x y, HasDerivAt F (dF g) g)
    (flat : ∀ g ∈ Ioo x y, F g * dF g = 0) : F y ^ 2 = F x ^ 2 := by
  have hder (g : ℝ) (hg : g ∈ Ioo x y) :
      HasDerivAt (fun t => F t ^ 2) 0 g := by
    have hh := (der g hg).pow 2
    change HasDerivAt (fun t => F t ^ 2) _ g at hh
    simpa [flat g hg, mul_assoc] using hh
  obtain ⟨_, _, hm⟩ := exists_hasDerivAt_eq_slope (fun t => F t ^ 2) (fun _ => 0)
    hxy (cont.pow 2) hder
  have hz := (eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp hm
  linarith

/-- A continuous slope locally constant wherever nonzero cannot connect an
active pressure zone to a flat plateau on a connected label interval. Apply to
the slope itself for ellipses, or an exponentially rescaled slope for the
nonlinear separated family. -/
theorem active_slope_propagates {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {F : X → ℝ} (cont : Continuous F)
    (loc : ∀ x, F x ≠ 0 → ∀ᶠ y in nhds x, F y = F x) {x : X} (active : F x ≠ 0)
    (y : X) : F y = F x := by
  let S := {z | F z = F x}
  have hclosed : IsClosed S := isClosed_eq cont continuous_const
  have hopen : IsOpen S := isOpen_iff_mem_nhds.mpr fun z hz => by
    have heq : F z = F x := hz
    filter_upwards [loc z (heq ▸ active)] with w hw
    exact hw.trans heq
  have huniv : S = univ := (show IsClopen S from ⟨hclosed, hopen⟩).eq_univ ⟨x, rfl⟩
  exact (show y ∈ S by simp [huniv])

/-- Three distinct meridional observations with noncollinear (R²,E₀)
values uniquely determine the coefficients of a linear force residual. -/
theorem independent_readings {a b c r₁ r₂ r₃ e₁ e₂ e₃ : ℝ}
    (noncol : (r₂ - r₃) * e₁ + (r₃ - r₁) * e₂ + (r₁ - r₂) * e₃ ≠ 0)
    (distinct : r₁ ≠ r₂)
    (h₁ : a * e₁ + b * r₁ + c = 0) (h₂ : a * e₂ + b * r₂ + c = 0)
    (h₃ : a * e₃ + b * r₃ + c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have h : a * ((r₂ - r₃) * e₁ + (r₃ - r₁) * e₂ + (r₁ - r₂) * e₃) = 0 := by
    linear_combination (r₂ - r₃) * h₁ + (r₃ - r₁) * h₂ + (r₁ - r₂) * h₃
  have ha := (mul_eq_zero.mp h).resolve_right noncol
  subst a
  have hb : b * (r₁ - r₂) = 0 := by linear_combination h₁ - h₂
  have hb' := (mul_eq_zero.mp hb).resolve_right (sub_ne_zero.mpr distinct)
  exact ⟨rfl, hb', by simpa [hb'] using h₁⟩

/-- The separated-shape ODE and three profile slopes cancel every term in the
undivided scalar MHD normal force equation. -/
theorem separated_balance {a β g b₀ b₁ E D rhoSq Q dQ K M : ℝ}
    (shape : D = a * E + b₀ + b₁ * rhoSq) (flux : dQ = -a * Q)
    (press : M = -b₁ * Q) (swirl : K = (2 * a * β * g - b₀) * Q) :
    dQ * (E + 2 * β * g) + Q * D + K + M * rhoSq = 0 := by
  rw [shape, flux, press, swirl]
  ring

/-- Exact derivatives of the nonlinear example in pressure times permeability
and toroidal flux squared. The exponential is evaluated at the physical label. -/
theorem nonlinear_profile_derivatives (g F₀ P₀ J₀ : ℝ) :
    HasDerivAt (fun t : ℝ => P₀ + F₀ ^ 2 / 2 * (Real.exp (-2 * t) - 1))
      (-(F₀ ^ 2 * Real.exp (-2 * g))) g ∧
    HasDerivAt (fun t : ℝ => J₀ - 2 * F₀ ^ 2 * t * Real.exp (-2 * t))
      (2 * (2 * g - 1) * F₀ ^ 2 * Real.exp (-2 * g)) g := by
  have he : HasDerivAt (fun t : ℝ => Real.exp (-2 * t)) (Real.exp (-2 * g) * (-2)) g := by
    simpa using ((hasDerivAt_id g).const_mul (-2)).exp
  constructor
  · convert (((he.sub_const 1).const_mul (F₀ ^ 2 / 2)).const_add P₀) using 1
    ring
  · convert (hasDerivAt_const g J₀).sub (((hasDerivAt_id g).const_mul (2 * F₀ ^ 2)).mul he)
      using 1
    · rfl
    · simp only [id_eq]
      ring

/-- The factor in the meridional circulation integral has mean at least one
on opposite radial offsets of an elliptic disk. -/
theorem paired_circulation_density {v : ℝ} (hv : |v| < 1) :
    2 ≤ 1 / (1 + v) + 1 / (1 - v) := by
  obtain ⟨h₁, h₂⟩ := abs_lt.mp hv
  have hp : 0 < (1 + v) * (1 - v) := mul_pos (by linarith) (by linarith)
  calc
    _ ≤ 2 / ((1 + v) * (1 - v)) := (le_div_iff₀ hp).mpr (by nlinarith only [sq_nonneg v])
    _ = _ := by field_simp [show 1 + v ≠ 0 by linarith, show 1 - v ≠ 0 by linarith]; ring

/-- Squared field and current consequences with outward-rounded SI constants.
B is the outer equatorial poloidal magnitude in teslas, j is the inner
meridional current magnitude divided by the minor scale in metres. -/
theorem nominal_field_current {μ d B j : ℝ}
    (muMin : 1.2566e-6 ≤ μ) (muMax : μ ≤ 1.2567e-6) (drop : 480652.98 ≤ d)
    (hB : 0 ≤ B) (hj : 0 ≤ j)
    (edge : B ^ 2 * (0.75 ^ 2 - 0.70 ^ 2) = 2 * μ * 0.75 ^ 2 * d)
    (current : (2 * Real.pi * 0.70 ^ 2) ^ 2 * d ≤
      j ^ 2 * μ * ((0.75 ^ 2 - 0.70 ^ 2) / 2)) :
    3.06 < B ∧ 1e7 < j := by
  have hμ : 0 ≤ μ := by linarith
  have hd : 0 ≤ d := by linarith
  have he := mul_le_mul muMin drop (by norm_num : (0 : ℝ) ≤ 480652.98) hμ
  have hπ : (2 * (3.14159 : ℝ) * 0.70 ^ 2) ^ 2 ≤ (2 * Real.pi * 0.70 ^ 2) ^ 2 := by
    have h := Real.pi_gt_d6
    gcongr
    linarith
  have hl := mul_le_mul hπ drop (by norm_num : (0 : ℝ) ≤ 480652.98) (sq_nonneg _)
  constructor
  · by_contra! h
    have hh := pow_le_pow_left₀ hB h 2
    nlinarith only [he, edge, hh]
  · by_contra! h
    have hh := mul_le_mul (pow_le_pow_left₀ hj h 2) muMax hμ (by norm_num)
    nlinarith only [hl, current, hh]

end PlasmaLean.Design.WarpedPressureProfile
