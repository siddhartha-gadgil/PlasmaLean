/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.BurnEquilibriumDistance
import Mathlib.Tactic

/-! # Stability of the round-pressure obstruction under C¹ pressure errors

Use the fixed Hilbert space of reference tangential one-forms. The weighted
Hodge map, the magnetic stress multiplier and physical squared energy are
pulled back to this Hilbert space. The normal-graph bounds for those
operators are derived in the companion manuscript.
-/

public section
noncomputable section
namespace PlasmaLean.Design.WarpedPressureStability

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem pairing_bound (A : E →L[ℝ] E) (x y : E) :
    |⟪x, A y⟫| ≤ ‖A‖ * (‖x‖ * ‖y‖) := by
  calc
    _ ≤ ‖x‖ * ‖A y‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖A‖ * ‖y‖) := mul_le_mul_of_nonneg_left (A.le_opNorm y) (norm_nonneg _)
    _ = _ := by ring

/-- Weak Hodge perturbation without differentiating either harmonic
representative. The difference has zero periods. It is admitted as a test in
both weak orthogonality identities. -/
theorem weak_hodge (A : E →L[ℝ] E) (u v : E)
    (ref : ⟪u - v, v⟫ = 0) (warped : ⟪u - v, A u⟫ = 0) :
    ‖u - v‖ ≤ ‖ContinuousLinearMap.id ℝ E - A‖ * ‖u‖ ∧ ‖v‖ ≤ ‖u‖ := by
  let D := u - v
  have h₁ : ⟪D, (ContinuousLinearMap.id ℝ E - A) u⟫ = ‖D‖ ^ 2 := by
    rw [sub_apply, ContinuousLinearMap.id_apply, inner_sub_right,
      show ⟪D, A u⟫ = 0 from warped, sub_zero]
    calc
      ⟪D, u⟫ = ⟪D, D + v⟫ := by rw [show D + v = u by simp [D]]
      _ = ‖D‖ ^ 2 := by rw [inner_add_right, show ⟪D, v⟫ = 0 from ref,
        real_inner_self_eq_norm_sq, add_zero]
  have hmain := pairing_bound (ContinuousLinearMap.id ℝ E - A) D u
  rw [h₁, abs_of_nonneg (sq_nonneg _)] at hmain
  have orth : ⟪v, D⟫ = 0 := by rw [real_inner_comm]; exact ref
  have hpy : ‖u‖ ^ 2 = ‖D‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, show u = D + v from (sub_add_cancel u v).symm,
      inner_add_left, inner_add_right, inner_add_right, orth,
      show ⟪D, v⟫ = 0 from ref, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  constructor
  · change ‖D‖ ≤ _
    rcases eq_or_lt_of_le (norm_nonneg D) with h | h
    · rw [← h]
      positivity
    · apply (mul_le_mul_iff_right₀ h).mp
      linarith only [hmain]
  · nlinarith only [hpy, sq_nonneg ‖D‖, norm_nonneg u, norm_nonneg v]

/-- The perturbed physical energy controls the reference L² norm. -/
theorem physical_energy (A : E →L[ℝ] E) (u : E) :
    (1 - ‖ContinuousLinearMap.id ℝ E - A‖) * ‖u‖ ^ 2 ≤ ⟪u, A u⟫ := by
  have h := (abs_le.mp (pairing_bound (ContinuousLinearMap.id ℝ E - A) u u)).2
  rw [sub_apply, ContinuousLinearMap.id_apply, inner_sub_right,
    real_inner_self_eq_norm_sq] at h
  linarith only [h]

/-- Compare two weak quadratic magnetic works without a radial derivative
of either of the two freely varying cohomology coefficients. -/
theorem stress_comparison (Q S : E →L[ℝ] E) (u v : E) {η : ℝ}
    (dist : ‖u - v‖ ≤ η * ‖u‖) (size : ‖v‖ ≤ ‖u‖) (sign : 0 ≤ ⟪v, Q v⟫) :
    -(‖S - Q‖ + 2 * ‖Q‖ * η) * ‖u‖ ^ 2 ≤ ⟪u, S u⟫ := by
  have h₁ := (abs_le.mp (pairing_bound (S - Q) u u)).1
  rw [sub_apply, inner_sub_right] at h₁
  have h₂ := (abs_le.mp (pairing_bound Q (u - v) u)).1
  have h₃ := (abs_le.mp (pairing_bound Q v (u - v))).1
  rw [inner_sub_left] at h₂
  rw [map_sub, inner_sub_right] at h₃
  have h₄ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right dist (norm_nonneg u)) (norm_nonneg Q)
  have h₅ := mul_le_mul_of_nonneg_left
    (mul_le_mul size dist (norm_nonneg (u - v)) (norm_nonneg u)) (norm_nonneg Q)
  linarith only [h₁, h₂, h₃, h₄, h₅, sign]

/-- Quantitative separator for the actual weak equilibrium equation, on the
whole tangential one-form Hilbert space. The work and energy units match the
choice of test multiplier and magnetic permeability. -/
theorem pressure_work_budget (A Q S : E →L[ℝ] E) (u v : E) {gap err : ℝ}
    (ref : ⟪u - v, v⟫ = 0) (pert : ⟪u - v, A u⟫ = 0) (sign : 0 ≤ ⟪v, Q v⟫)
    (measured : ⟪u, S u⟫ ≤ -gap + err) :
    gap ≤ err + (‖S - Q‖ + 2 * ‖Q‖ * ‖ContinuousLinearMap.id ℝ E - A‖) * ‖u‖ ^ 2 := by
  obtain ⟨d, s⟩ := weak_hodge A u v ref pert
  linarith only [stress_comparison Q S u v d s sign, measured]

/-- Fully explicit graph perturbation budget. The two small parameters are
the distortion of the differential and its displacement in metres. The
physical energy bound is measured in the actual warped shell. -/
theorem graph_budget (A Q S : E →L[ℝ] E) (u v : E) {gap err e d M L K : ℝ}
    (hd : 0 ≤ d) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (warp : ‖ContinuousLinearMap.id ℝ E - A‖ ≤ 12 * e) (small : 12 * e ≤ 1 / 2)
    (op : ‖Q‖ ≤ M) (change : ‖S - Q‖ ≤ 22 * M * e + 2 * L * d)
    (energy : ⟪u, A u⟫ ≤ K)
    (ref : ⟪u - v, v⟫ = 0) (pert : ⟪u - v, A u⟫ = 0) (sign : 0 ≤ ⟪v, Q v⟫)
    (measured : ⟪u, S u⟫ ≤ -gap + err) :
    gap ≤ err + (92 * M * e + 4 * L * d) * K := by
  have cost := pressure_work_budget A Q S u v ref pert sign measured
  have he : 0 ≤ e := by linarith only [norm_nonneg (ContinuousLinearMap.id ℝ E - A), warp]
  have hn : ‖u‖ ^ 2 ≤ 2 * K := by
    have h := physical_energy A u
    have b := mul_le_mul_of_nonneg_right (warp.trans small) (sq_nonneg ‖u‖)
    linarith only [h, b, energy]
  have w := mul_le_mul op warp (norm_nonneg _) hM
  have hh : ‖S - Q‖ + 2 * ‖Q‖ * ‖ContinuousLinearMap.id ℝ E - A‖ ≤
      46 * M * e + 2 * L * d := by linarith only [change, w]
  have hb := mul_le_mul hh hn (sq_nonneg _) (by positivity)
  linarith only [cost, hb]

/-- The outboard and inboard contributions to the reference angular magnetic
work have a definite sign when paired at opposite cosine values. -/
theorem angular_pair {R r t : ℝ} (hr : 0 ≤ r)
    (minus : 0 < R - r * t) (plus : 0 < R + r * t) :
    t / (R + r * t) + (-t) / (R - r * t) =
      -(2 * r * t ^ 2) / ((R + r * t) * (R - r * t)) ∧
    t / (R + r * t) + (-t) / (R - r * t) ≤ 0 := by
  have h : t / (R + r * t) + (-t) / (R - r * t) =
      -(2 * r * t ^ 2) / ((R + r * t) * (R - r * t)) := by
    rw [div_add_div _ _ plus.ne' minus.ne']
    congr 1
    ring
  refine ⟨h, ?_⟩
  rw [h]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
    (mul_nonneg plus.le minus.le)

/-- The actual squared-field integral diverges if the profile error tends to
zero while the reference pressure work remains strictly negative. -/
theorem energy_floor {gap err M e L d K : ℝ}
    (price : 0 < 92 * M * e + 4 * L * d)
    (budget : gap ≤ err + (92 * M * e + 4 * L * d) * K) :
    (gap - err) / (92 * M * e + 4 * L * d) ≤ K := by
  apply (div_le_iff₀ price).mpr
  linarith only [budget]

/-- For a fixed energy cap, a profile continuous at launch in the stated
errors cannot be realized by any of the equilibria obeying the budget at
arbitrarily early times. This uses no assumed continuity of the fields. -/
theorem eventually_excluded {T : Type*} {l : Filter T} (dist dx err : T → ℝ)
    {gap M L K : ℝ} (hg : 0 < gap)
    (hd : Filter.Tendsto dist l (nhds 0)) (hx : Filter.Tendsto dx l (nhds 0))
    (he : Filter.Tendsto err l (nhds 0)) :
    ∀ᶠ t in l, ¬ gap ≤ err t + (92 * M * dx t + 4 * L * dist t) * K := by
  have h := he.add (((hx.const_mul (92 * M)).add (hd.const_mul (4 * L))).mul_const K)
  simp only [mul_zero, add_zero, zero_mul] at h
  exact (h.eventually_lt_const hg).mono fun _ h' => not_le_of_gt h'

end PlasmaLean.Design.WarpedPressureStability
