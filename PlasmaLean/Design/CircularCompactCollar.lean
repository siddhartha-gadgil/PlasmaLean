/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularFirstContact
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic.FinCases

/-! # Uniform first-contact estimates on a compact collar -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Lorentz
open Set Matrix

/-- Nonvanishing and first-order tangency on a compact collar suffice for the
uniform bounds on the corrected distance and its derivative. -/
theorem compact_geometry {a k width : ℝ} {B n : Vec3 → Vec3} {r : Vec3 → ℝ}
    (ha : a ≠ 0) (cp : IsCompact {y | r y ∈ Icc 0 width})
    (hb : ∀ y, r y ∈ Icc 0 width → ContDiffAt ℝ 1 B y)
    (hn : ∀ y, r y ∈ Icc 0 width → ContDiffAt ℝ 1 n y)
    (nz : ∀ y, r y ∈ Icc 0 width → B y ⬝ᵥ B y ≠ 0)
    (grad : ∀ y, r y ∈ Icc 0 width →
      ∃ R : Vec3 →L[ℝ] ℝ, HasFDerivAt r R y ∧ ∀ w, R w = w ⬝ᵥ n y)
    (tan : ∀ y, r y ∈ Icc 0 width → |B y ⬝ᵥ n y| ≤ k * r y) :
    ∃ C A D : ℝ, Geometry a C A D width B n r := by
  have dd : ∀ y, r y ∈ Icc 0 width →
      ContDiffAt ℝ 1 (fun x => B x ⬝ᵥ B x) y := by
    intro y hy
    have b := contDiffAt_pi.mp (hb y hy)
    simp only [dotProduct, Fin.sum_univ_three]
    exact (((b 0).mul (b 0)).add ((b 1).mul (b 1))).add ((b 2).mul (b 2))
  have cc : ∀ y, r y ∈ Icc 0 width → ContDiffAt ℝ 1 (coeff a B n) y := by
    intro y hy
    have b := contDiffAt_pi.mp (hb y hy)
    have m := contDiffAt_pi.mp (hn y hy)
    have cr : ContDiffAt ℝ 1 (fun x => B x ⨯₃ n x) y := by
      apply contDiffAt_pi.mpr
      intro i
      fin_cases i
      · exact ((b 1).mul (m 2)).sub ((b 2).mul (m 1))
      · exact ((b 2).mul (m 0)).sub ((b 0).mul (m 2))
      · exact ((b 0).mul (m 1)).sub ((b 1).mul (m 0))
    exact ((contDiffAt_const.mul (dd y hy)).inv (mul_ne_zero ha (nz y hy))).smul cr
  let F := fun y => 3 * ‖B y‖ / |B y ⬝ᵥ B y|
  obtain ⟨c, hc⟩ := cp.exists_bound_of_continuousOn (f := coeff a B n)
    (fun y hy => (cc y hy).continuousAt.continuousWithinAt)
  obtain ⟨d, hd⟩ := cp.exists_bound_of_continuousOn (f := fderiv ℝ (coeff a B n))
    (fun y hy => ((cc y hy).continuousAt_fderiv one_ne_zero).continuousWithinAt)
  obtain ⟨m, hm⟩ := cp.exists_bound_of_continuousOn (f := F) (by
    intro y hy
    exact ((continuousAt_const.mul (hb y hy).continuousAt.norm).div
      (dd y hy).continuousAt.abs (abs_ne_zero.mpr (nz y hy))).continuousWithinAt)
  refine ⟨3 * |c| + 1, |m| * |k|, 3 * |d|, by positivity, by positivity, by positivity, ?_⟩
  intro y hy
  obtain ⟨R, hR, hr⟩ := grad y hy
  refine ⟨nz y hy, ?_, ?_, R, _, hR, hr,
    ((cc y hy).differentiableAt one_ne_zero).hasFDerivAt, ?_⟩
  · linarith [(hc y hy).trans (le_abs_self c)]
  · have hF : F y ≤ |m| := (le_abs_self _).trans
      ((Real.norm_eq_abs (F y) ▸ hm y hy).trans (le_abs_self m))
    calc
      _ = F y * |B y ⬝ᵥ n y| := by rw [abs_div]; unfold F; ring
      _ ≤ |m| * (|k| * r y) := mul_le_mul hF
        ((tan y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self k) hy.1))
        (abs_nonneg _) (abs_nonneg _)
      _ = _ := (mul_assoc _ _ _).symm
  · linarith [(hd y hy).trans (le_abs_self d)]

end PlasmaLean.Circular.Lorentz
