/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Contract.StellaratorContract
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # The central axis and relative winding in the repeated vacuum vessel

The Cartesian return map is regular at the center. Relative errors from the
center control angular winding right down to the axis. Rotations here are in
turns per physical toroidal circuit. -/

public section
noncomputable section
namespace PlasmaLean.Design.VacuumReturn

open Filter Function Set PlasmaLean.Fields
open scoped Topology

/-- The constant and action-linear terms from an angular mode of index one.
The coefficients of the Bessel profile have already been divided by radius. -/
theorem axis_one_mode {n : ℝ} (mode : 0 < n) (c : ℝ) :
    (n ^ 2 * c ^ 2) / (2 * n) = n * c ^ 2 / 2 ∧
    2 / (2 * n) * (2 * n ^ 2 * (n ^ 2 / 8) + 4 * (n ^ 2 / 8) ^ 2) * c ^ 2 =
      5 * n ^ 3 * c ^ 2 / 16 := by
  constructor
  · field_simp
  · field_simp
    ring

/-- The corresponding terms for an angular mode of index two. -/
theorem axis_two_mode {n : ℝ} (mode : 0 < n) (c : ℝ) :
    (1 + 3) * c ^ 2 / n = 4 * c ^ 2 / n ∧
    2 / n * (n ^ 2 + 12 * (n ^ 2 / 12)) * c ^ 2 = 4 * n * c ^ 2 := by
  constructor <;> field_simp <;> ring

/-- The one-cell map fixes the locally unique full-turn fixed point whenever
the one-cell image stays in its uniqueness neighborhood. -/
theorem cell_fixes_axis {X : Type*} (cell : X → X) (N : ℕ) {axis : X} {U : Set X}
    (fullTurn : cell^[N] axis = axis) (inside : cell axis ∈ U)
    (unique : ∀ x ∈ U, cell^[N] x = x → x = axis) :
    cell axis = axis := by
  apply unique _ inside
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', fullTurn]

/-- A relative error in the transverse displacement controls the continuous
argument about the axis uniformly as the radius shrinks to zero. -/
theorem argument_of_relative_error {δ : ℝ} (target : 0 < δ) :
    ∃ η > 0, ∀ a b : ℂ, 0 < ‖b‖ → ‖a - b‖ < η * ‖b‖ →
      |(a / b).arg| < δ := by
  have cont := Metric.continuousAt_iff.mp (Complex.continuousAt_arg Complex.one_mem_slitPlane)
  obtain ⟨η, hη, close⟩ := cont δ target
  refine ⟨η, hη, fun a b hb error => ?_⟩
  have h : dist (a / b) 1 < η := by
    rw [dist_eq_norm, div_sub_one (norm_pos_iff.mp hb), norm_div]
    exact (div_lt_iff₀ hb).mpr error
  simpa [Real.dist_eq] using close h

/-- Exact interval for the additional prescribed rotation between the two
certified radii. The upper endpoint is strictly below the design threshold. -/
theorem inner_rotation_interval {left right : ℝ}
    (a : left ≤ 14196226601 / 137438953472)
    (b : 15781467466 / 137438953472 ≤ right)
    (c : right ≤ 15781467467 / 137438953472) :
    left < 5 * Real.sqrt 2 / 64 ∧ 5 * Real.sqrt 2 / 64 < right ∧ right < 0.115 := by
  have sq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have pos := Real.sqrt_nonneg (2 : ℝ)
  have lo : (1.414 : ℝ) < Real.sqrt 2 := by nlinarith
  have hi : Real.sqrt 2 < 1.415 := by nlinarith
  exact ⟨by linarith, by linarith, by linarith⟩

/-- A verified upper bound on each lifted return accumulates without any
assumption that the orbit is quasiperiodic or has a rotation limit. -/
theorem iterated_winding (angle : ℕ → ℝ) {lo hi : ℝ}
    (steps : ∀ j, lo ≤ angle (j + 1) - angle j ∧ angle (j + 1) - angle j ≤ hi)
    (n : ℕ) :
    n * lo ≤ angle n - angle 0 ∧ angle n - angle 0 ≤ n * hi := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨lower, upper⟩ := steps n
    rw [Nat.cast_succ]
    constructor <;> nlinarith [ih.1, ih.2]

/-- Any rotation limit of this orbit inherits the same per-turn bounds. -/
theorem winding_limit (angle : ℕ → ℝ) {lo hi ι : ℝ}
    (steps : ∀ j, lo ≤ angle (j + 1) - angle j ∧ angle (j + 1) - angle j ≤ hi)
    (limit : Tendsto (fun n : ℕ => (angle n - angle 0) / n) atTop (𝓝 ι)) :
    lo ≤ ι ∧ ι ≤ hi := by
  have trapped : ∀ᶠ n : ℕ in atTop,
      lo ≤ (angle n - angle 0) / n ∧ (angle n - angle 0) / n ≤ hi := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have pos : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨l,h⟩ := iterated_winding angle steps n
    exact ⟨(le_div_iff₀ pos).mpr (by linarith only [l]), (div_le_iff₀ pos).mpr
      (by linarith only [h])⟩
  exact ⟨ge_of_tendsto limit (trapped.mono fun _ h => h.1),
    le_of_tendsto limit (trapped.mono fun _ h => h.2)⟩

/-- The round subbore contained in the third invariant torus occupies over
one fifth of the actual volume even with the stated radial wall uncertainty. -/
theorem central_volume {V central reference : ℝ} (size : 0 < reference)
    (inside : 0.45 ^ 2 * reference ≤ central) (wall : V ≤ 1.005 ^ 2 * reference) :
    0.2 * V < central := by linarith

/-- Requiring the one-eighth threshold on a set that also contains the new
inner torus is impossible in the project's actual C1 predicate. -/
theorem no_extended_C1 {μ Imax : ℝ} {B : Space → Space} {S : Set Contract.SurfaceData}
    {s : Contract.SurfaceData} (included : s ∈ S) (rotation : s.iota = 5 * Real.sqrt 2 / 64) :
    ¬ Contract.CurrentFreeTransform μ B S Imax (1 / 8) := by
  intro h
  have bound := h.iota_ge s included
  rw [rotation, abs_of_nonneg (by positivity)] at bound
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

end PlasmaLean.Design.VacuumReturn
