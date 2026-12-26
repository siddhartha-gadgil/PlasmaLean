/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Algebra.QuadraticDiscriminant
public import PlasmaLean.Design.CircularMovingPairingTest

/-! # The area-weighted energy of periodic scalar traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.SmoothBoundary
open Fields MeasureTheory Construction.Flow.Persist

theorem weightedRow_nonneg (i : CurvedFace) (h : AnglePoint → ℝ) :
    0 ≤ weightedRow i h h := by
  apply integral_nonneg
  intro q
  change 0 ≤ i.area q * h q * h q
  rw [mul_assoc]
  exact mul_nonneg (jac_positive i.toClockFace q).le (mul_self_nonneg _)

theorem weightedRow_cauchy (i : CurvedFace) {h r : AnglePoint → ℝ}
    (ch : Continuous h) (cr : Continuous r) :
    weightedRow i h r ^ 2 ≤ weightedRow i h h * weightedRow i r r := by
  have ca : Continuous i.area := jac_cont i.toClockFace
  have pos (t : ℝ) : 0 ≤ weightedRow i h h * (t*t) + 2 * weightedRow i h r * t +
      weightedRow i r r := by
    refine (weightedRow_nonneg i (fun q => t * h q + r q)).trans (le_of_eq ?_)
    have hh := (cell_integrable ((ca.mul ch).mul ch)).mul_const (t*t)
    have hr := ((cell_integrable ((ca.mul ch).mul cr)).const_mul 2).mul_const t
    have rr := cell_integrable ((ca.mul cr).mul cr)
    unfold weightedRow
    erw [← integral_mul_const,← integral_const_mul,← integral_mul_const,
      ← integral_add hh hr,← integral_add (hh.add hr) rr]
    apply integral_congr_ae
    filter_upwards with q
    simp only [Pi.mul_apply,Pi.add_apply]
    ring
  have d := discrim_le_zero pos
  unfold discrim at d
  nlinarith only [d]

theorem weightedRow_definite (i : CurvedFace) {h : AnglePoint → ℝ}
    (ch : Continuous h) (ph : Periodic h) (zero : weightedRow i h h = 0) : h = 0 := by
  apply weightedRow_test i ch ph
  intro r cr _
  have d := weightedRow_cauchy i cr.continuous ch
  rw [zero,mul_zero] at d
  exact sq_eq_zero_iff.mp (le_antisymm d (sq_nonneg _))

end PlasmaLean.Circular.CoilControl.SmoothBoundary
