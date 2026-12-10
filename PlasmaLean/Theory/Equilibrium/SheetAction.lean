/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# Comparison of magnetic pressure jumps at fixed periods

In physical linearizing angles the pairing of the inner magnetic trace with
the constant action covector is constant. A periodic primitive realizes
equality of any trial and exact traces in the same cohomology class at an
actual point of the fundamental square. A second periodic corrector gives
an explicit cubic remainder for the squared-strength jump. Existence of the
exact trace and solution of the cohomological equation are inputs.
-/

public section
noncomputable section

namespace PlasmaLean.Equilibrium.SheetAction

open Set
open scoped InnerProductSpace

/-- The universal-cover angles and a single cotangent fibre. -/
abbrev Angles := ℝ × ℝ

/-- Angular covectors act on coordinate tangent velocities. -/
abbrev Covector := Angles →L[ℝ] ℝ

/-- A differentiable scalar on the two-angle torus, written on its cover. -/
structure PeriodicPotential (period : ℝ) where
  value : Angles → ℝ
  differentiable : Differentiable ℝ value
  firstPeriod : ∀ y, Function.Periodic (fun x => value (x, y)) period
  secondPeriod : ∀ x, Function.Periodic (fun y => value (x, y)) period

/-- A compact fundamental square including its boundary. -/
def square (period : ℝ) : Set Angles := Icc 0 period ×ˢ Icc 0 period

/-- A global maximum on the cover is represented in the fundamental square.
Using the global maximum also handles points on a seam of that square. -/
theorem PeriodicPotential.exists_critical {p : ℝ} (u : PeriodicPotential p) (hp : 0 < p) :
    ∃ z ∈ square p, fderiv ℝ u.value z = 0 := by
  have hc : IsCompact (square p) := isCompact_Icc.prod isCompact_Icc
  have hne : (square p).Nonempty := ⟨(0, 0), ⟨le_rfl, hp.le⟩, ⟨le_rfl, hp.le⟩⟩
  obtain ⟨z, hz, hmax⟩ := hc.exists_isMaxOn hne u.differentiable.continuous.continuousOn
  refine ⟨z, hz, IsLocalMax.fderiv_eq_zero ?_⟩
  apply Filter.Eventually.of_forall
  rintro ⟨x, y⟩
  let rep := toIcoMod hp 0
  have hrep (s : ℝ) : rep s ∈ Icc 0 p := Ico_subset_Icc_self (toIcoMod_mem_Ico' hp s)
  have hx : u.value (rep x, rep y) = u.value (x, rep y) :=
    (u.firstPeriod (rep y)).sub_zsmul_eq (toIcoDiv hp 0 x)
  have hy : u.value (x, rep y) = u.value (x, y) :=
    (u.secondPeriod x).sub_zsmul_eq (toIcoDiv hp 0 y)
  exact (hx.trans hy) ▸ hmax ⟨hrep x, hrep y⟩

/-- Two covector traces whose difference is an exact periodic derivative
agree at a point on the torus. -/
theorem exists_equal_trace {p : ℝ} (hp : 0 < p) (u : PeriodicPotential p)
    {β trial : Angles → Covector}
    (hprimitive : ∀ z, β z = trial z + fderiv ℝ u.value z) :
    ∃ z ∈ square p, β z = trial z := by
  obtain ⟨z, hz, hzero⟩ := u.exists_critical hp
  exact ⟨z, hz, by simpa [hzero] using hprimitive z⟩

/-- At fixed periods an exact constant energy belongs to the actual range
of every trial Hamiltonian on the square. -/
theorem exact_jump_mem_trial_range {p jump : ℝ} (hp : 0 < p) (u : PeriodicPotential p)
    (score : Angles → Covector → ℝ) {β trial : Angles → Covector}
    (hprimitive : ∀ z, β z = trial z + fderiv ℝ u.value z)
    (hjump : ∀ z, score z (β z) = jump) :
    ∃ z ∈ square p, jump = score z (trial z) := by
  obtain ⟨z, hz, heq⟩ := exists_equal_trace hp u hprimitive
  exact ⟨z, hz, heq ▸ (hjump z).symm⟩

/-- Exact constant pressure jumps in the same cohomology class are unique
for a fixed seed strength and metric, even when their traces differ. -/
theorem exact_jump_unique {p first second : ℝ} (hp : 0 < p) (u : PeriodicPotential p)
    (score : Angles → Covector → ℝ) {β γ : Angles → Covector}
    (hprimitive : ∀ z, β z = γ z + fderiv ℝ u.value z)
    (hβ : ∀ z, score z (β z) = first) (hγ : ∀ z, score z (γ z) = second) :
    first = second := by
  obtain ⟨z, _, h⟩ := exact_jump_mem_trial_range hp u score hprimitive hβ
  exact h.trans (hγ z)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Pointwise squared-strength jump after a covector increment in a
physical orthonormal frame. -/
theorem trial_norm_jump (h a : V) (t : ℝ) :
    ‖h + t • a‖ ^ 2 - ‖h‖ ^ 2 = 2 * t * ⟪h, a⟫_ℝ + t ^ 2 * ‖a‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Bounds on the squared norm of the constant action covector give a
two-sided jump certificate for every exact solution of those periods.
The linear map at each angle sends covectors to their physical components. -/
theorem action_jump_bounds {p t jump slope lo hi : ℝ} (hp : 0 < p)
    (u : PeriodicPotential p) (frame : Angles → Covector →ₗ[ℝ] V)
    (α β : Angles → Covector) (a : Covector)
    (hprimitive : ∀ z, β z = (α z + t • a) + fderiv ℝ u.value z)
    (hexact : ∀ z, ‖frame z (β z)‖ ^ 2 - ‖frame z (α z)‖ ^ 2 = jump)
    (hpair : ∀ z, ⟪frame z (α z), frame z a⟫_ℝ = slope)
    (hbounds : ∀ z ∈ square p, lo ≤ ‖frame z a‖ ^ 2 ∧ ‖frame z a‖ ^ 2 ≤ hi) :
    2 * t * slope + t ^ 2 * lo ≤ jump ∧ jump ≤ 2 * t * slope + t ^ 2 * hi := by
  obtain ⟨z, hz, h⟩ := exists_equal_trace hp u hprimitive
  have he := hexact z
  rw [h, map_add, map_smul, trial_norm_jump, hpair] at he
  rw [← he]
  obtain ⟨hl, hu⟩ := hbounds z hz
  exact ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_left hl (sq_nonneg t)),
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (sq_nonneg t))⟩

/-- Squared-strength identity including a second-order corrector that
solves the surface cohomological equation. -/
theorem corrected_trial_norm_jump (h a z : V) (t mean : ℝ)
    (hcorrect : 2 * ⟪h, z⟫_ℝ + ‖a‖ ^ 2 = mean) :
    ‖h + t • a + t ^ 2 • z‖ ^ 2 - ‖h‖ ^ 2 - (2 * t * ⟪h, a⟫_ℝ + t ^ 2 * mean) =
      t ^ 3 * (2 * ⟪a, z⟫_ℝ + t * ‖z‖ ^ 2) := by
  have h₁ := trial_norm_jump h a t
  have h₂ := trial_norm_jump (h + t • a) z (t ^ 2)
  rw [inner_add_left, real_inner_smul_left] at h₂
  linear_combination h₁ + h₂ + t ^ 2 * hcorrect

/-- Uniform cubic error, including its quartic coefficient, for the exact
jump on every accepted action. The cohomological corrector and uniform
pointwise metric bounds are supplied explicitly. -/
theorem pressure_quadratic_error {p t jump slope mean C D : ℝ} (hp : 0 < p)
    (u χ : PeriodicPotential p) (frame : Angles → Covector →ₗ[ℝ] V)
    (α β : Angles → Covector) (a : Covector)
    (hprimitive : ∀ z, β z = (α z + t • a + t ^ 2 • fderiv ℝ χ.value z) +
      fderiv ℝ u.value z)
    (hexact : ∀ z, ‖frame z (β z)‖ ^ 2 - ‖frame z (α z)‖ ^ 2 = jump)
    (hpair : ∀ z, ⟪frame z (α z), frame z a⟫_ℝ = slope)
    (hcorrect : ∀ z, 2 * ⟪frame z (α z), frame z (fderiv ℝ χ.value z)⟫_ℝ +
      ‖frame z a‖ ^ 2 = mean)
    (hbounds : ∀ z ∈ square p, |⟪frame z a, frame z (fderiv ℝ χ.value z)⟫_ℝ| ≤ C ∧
      ‖frame z (fderiv ℝ χ.value z)‖ ^ 2 ≤ D) :
    |jump - (2 * t * slope + t ^ 2 * mean)| ≤ |t| ^ 3 * (2 * C + |t| * D) := by
  obtain ⟨z, hz, h⟩ := exists_equal_trace hp u hprimitive
  have he := hexact z
  rw [h, map_add, map_add, map_smul, map_smul] at he
  have hc := corrected_trial_norm_jump (frame z (α z)) (frame z a)
    (frame z (fderiv ℝ χ.value z)) t mean (hcorrect z)
  rw [he, hpair z] at hc
  rw [hc, abs_mul, abs_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_nonneg (sq_nonneg ‖frame z (fderiv ℝ χ.value z)‖)]
  obtain ⟨hC, hD⟩ := hbounds z hz
  exact add_le_add (mul_le_mul_of_nonneg_left hC (by norm_num))
    (mul_le_mul_of_nonneg_left hD (abs_nonneg _))

end PlasmaLean.Equilibrium.SheetAction
