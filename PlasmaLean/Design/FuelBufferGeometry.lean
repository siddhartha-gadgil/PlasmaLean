/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # Spatial constraints on a tritium-free ignition buffer

These tests use the positive tensor obtained by averaging the squared transport
velocity against the scalar-pressure weight. The radius and layer half-width
are in metres in the two numerical corollaries.
-/

public section
noncomputable section
namespace PlasmaLean.Design.FuelBufferGeometry

open MeasureTheory Set

/-- Extend a force measurement on compact test Hessians to a linear stress
dominated by the prescribed pointwise support function after integration.
The Hessian is injective on compact smooth tests on a Euclidean open set. -/
theorem test_duality {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (H : V →ₗ[ℝ] W) (inj : Function.Injective H)
    (force : V →ₗ[ℝ] ℝ) (cap : W → ℝ)
    (hom : ∀ c : ℝ, 0 < c → ∀ w, cap (c • w) = c * cap w)
    (subadd : ∀ v w, cap (v + w) ≤ cap v + cap w) :
    (∀ v, force v ≤ cap (H v)) ↔
      ∃ stress : W →ₗ[ℝ] ℝ, (∀ v, stress (H v) = force v) ∧ ∀ w, stress w ≤ cap w := by
  constructor
  · intro bound
    let e := LinearEquiv.ofInjective H inj
    let f : H.range →ₗ[ℝ] ℝ := force.comp e.symm.toLinearMap
    have dom (w : H.range) : f w ≤ cap w := by
      have h := bound (e.symm w)
      simpa [f, e] using h
    obtain ⟨g, agree, allBound⟩ :=
      exists_extension_of_le_sublinear (⟨H.range, f⟩ : W →ₗ.[ℝ] ℝ) cap hom subadd dom
    refine ⟨g, fun v => ?_, allBound⟩
    have h := agree (e v)
    simpa [f, e] using h
  · rintro ⟨g, agree, bound⟩ v
    rw [← agree]
    exact bound (H v)

/-- The three-dimensional tent integrates to the factor required by the
sharp ball test, after division by the solid angle. -/
theorem radial_tent_mass (R : ℝ) :
    (∫ r in (0 : ℝ)..R, (R - r) * r ^ 2) = R ^ 4 / 12 := by
  simp_rw [show ∀ r : ℝ, (R - r) * r ^ 2 = R * r ^ 2 - r ^ 3 by intro; ring]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    integral_pow, integral_pow]
  norm_num
  ring

/-- The cone's negative tangential Hessian can only increase the outward
radial moment required on its boundary. Solid angle is normalized to one. -/
theorem ball_trace {C R normal tangential : ℝ} (radius : 0 < R)
    (positive : 0 ≤ tangential)
    (balance : C * R ^ 4 / 12 ≤ R ^ 2 * normal - tangential) :
    C * R ^ 2 / 12 ≤ normal := by
  apply le_of_mul_le_mul_left (a := R ^ 2) _ (by positivity)
  nlinarith

@[expose] def quadraticStress (C : ℝ) (x : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  C / 12 * x i * x j

/-- Positive semidefiniteness of the field attaining the sharp constant. -/
theorem quadratic_form (C : ℝ) (x v : Fin 3 → ℝ) :
    (∑ i, ∑ j, v i * quadraticStress C x i j * v j) =
      C / 12 * (∑ i, v i * x i) ^ 2 := by
  simp [quadraticStress, Fin.sum_univ_succ]
  ring

/-- The trace constraint on the extremizer uses the largest radius only. -/
theorem quadratic_trace (C : ℝ) (x : Fin 3 → ℝ) :
    (∑ i, quadraticStress C x i i) = C / 12 * (∑ i, x i ^ 2) := by
  simp [quadraticStress, Fin.sum_univ_succ]
  ring

private def partialAt (i : Fin 3) (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  deriv (fun t => f (fun k => x k + if k = i then t else 0)) 0

private theorem divergence_term (C : ℝ) (i j : Fin 3) (x : Fin 3 → ℝ) :
    partialAt j (fun y => quadraticStress C y i j) x =
      C / 12 * (x i + if i = j then x j else 0) := by
  by_cases equal : i = j
  · subst j
    simp only [partialAt, quadraticStress, ↓reduceIte]
    have h : HasDerivAt (fun t : ℝ => x i + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x i)
    have d := ((h.const_mul (C / 12)).mul h).deriv
    simp only [add_zero, mul_one] at d
    convert d using 1
    ring
  · simp [partialAt, quadraticStress, equal]

/-- Double coordinate divergence of the explicit rank-one extremizer.
Each coordinate partial is the actual one-dimensional directional derivative. -/
theorem quadratic_double_divergence (C : ℝ) (x : Fin 3 → ℝ) :
    (∑ i, ∑ j, deriv (fun t : ℝ => deriv (fun u : ℝ => quadraticStress C
      (fun k => (x k + if k = i then t else 0) + if k = j then u else 0) i j) 0) 0) = C := by
  change (∑ i, ∑ j, partialAt i (partialAt j (fun y => quadraticStress C y i j)) x) = C
  have h (i j : Fin 3) :
      partialAt i (partialAt j (fun y => quadraticStress C y i j)) x =
        C / 12 * (1 + if i = j then 1 else 0) := by
    simp_rw [funext (divergence_term C i j)]
    unfold partialAt
    by_cases eq : i = j
    · subst j
      simp only [↓reduceIte]
      have d : HasDerivAt (fun t : ℝ => x i + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (x i)
      exact ((d.add d).const_mul _).deriv
    · simp [eq]
  simp_rw [h]
  simp [Fin.sum_univ_succ]
  ring

/-- Width bound in a closed smooth distance layer, after applying the
positive Hessian bound to both end faces and the curved interior. -/
theorem shell_width {C w κ M a A ρ : ℝ} (lowArea : 0 < a) (width : 0 ≤ w)
    (curved : 0 ≤ κ) (cap : 0 ≤ M) (areas : A ≤ ρ * a)
    (test : C * a * w ^ 2 ≤ M * (2 * A + 2 * κ * w * A)) :
    C * w ^ 2 ≤ 2 * M * ρ * (1 + κ * w) := by
  have term := mul_le_mul_of_nonneg_left areas (show 0 ≤ M * (2 + 2 * κ * w) by positivity)
  apply le_of_mul_le_mul_left (a := a) _ lowArea
  nlinarith

/-- The sharp ball calculation for a measured local source as well as a
uniform cap. It uses only one weighted average of the local source. -/
theorem distributed_source {R C M source : ℝ} (pos : 0 < R)
    (test : (C - source) * R ^ 2 ≤ 12 * M) :
    C - 12 * M / R ^ 2 ≤ source := by
  have h : C - source ≤ 12 * M / R ^ 2 := (le_div_iff₀ (sq_pos_of_pos pos)).mpr test
  linarith

private theorem radius_of_cap {R C K r κ : ℝ} (test : C * R ^ 2 ≤ K)
    (hot : κ ≤ C) (pos : 0 ≤ κ) (radius : 0 ≤ r) (miss : K < κ * r ^ 2) : R < r := by
  by_contra! hr
  have sq : r ^ 2 ≤ R ^ 2 := (sq_le_sq₀ radius (radius.trans hr)).mpr hr
  have bound := mul_le_mul hot sq (sq_nonneg r) (pos.trans hot)
  linarith

/-- Physical ball radii for the unit, common constant and bounded-core-rate
tests, respectively. The last two use matched initial pressure rates. -/
theorem physical_ball {R C : ℝ} (test : C * R ^ 2 ≤ 12 * 480652.9902 * 299792458 ^ 2) :
    (130000 ≤ C → R < 2e9) ∧ (25000 ≤ C → R < 4.56e9) ∧
    (11800 ≤ C → R < 6.63e9) := by
  refine ⟨fun h => radius_of_cap test h ?_ ?_ ?_, fun h => radius_of_cap test h ?_ ?_ ?_,
    fun h => radius_of_cap test h ?_ ?_ ?_⟩ <;> norm_num

/-- Half-widths for a closed curved layer with the stated measured area
and curvature budgets, in the same three rate regimes as the ball test. -/
theorem physical_shell {w C κ ρ : ℝ}
    (area : ρ ≤ 1.1) (areaPos : 0 ≤ ρ) (bend : κ * w ≤ 0.05)
    (test : C * w ^ 2 ≤ 2 * (480652.9902 * 299792458 ^ 2) * ρ * (1 + κ * w)) :
    (130000 ≤ C → w < 8.77e8) ∧ (25000 ≤ C → w < 2e9) ∧
    (11800 ≤ C → w < 2.91e9) := by
  have h₂ := mul_le_mul_of_nonneg_left bend areaPos
  have h₃ : C * w ^ 2 ≤ 2.31 * (480652.9902 * 299792458 ^ 2) := by nlinarith
  refine ⟨fun h => radius_of_cap h₃ h ?_ ?_ ?_, fun h => radius_of_cap h₃ h ?_ ?_ ?_,
    fun h => radius_of_cap h₃ h ?_ ?_ ?_⟩ <;> norm_num

/-- At this radius an additional local source must provide the stated
cone-weighted average, even if it occupies a dense subset of the ball. -/
theorem physical_source {C source : ℝ} (hot : 130000 ≤ C)
    (test : (C - source) * (1e10 : ℝ) ^ 2 ≤ 12 * 480652.9902 * 299792458 ^ 2) :
    124800 < source := by linarith

end PlasmaLean.Design.FuelBufferGeometry
