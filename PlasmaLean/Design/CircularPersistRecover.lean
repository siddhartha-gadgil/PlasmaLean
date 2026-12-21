/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRotationRecover
public import PlasmaLean.Design.CircularPersistQuotient

/-! # Cohomological inversion under a sixth-power divisor bound -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open Real

variable {b A σ Ω γ : ℝ} {f : ℂ → ℂ}

theorem solve_eq_six (pg : 0 < γ)
    (lb : ∀ k : ℤ, k ≠ 0 → γ ≤ |(k:ℝ)|^6 * ‖divisor Ω k‖)
    (h : Band b A f) (ha : 0 ≤ A) (zero : coefficients f 0 = 0)
    {w : ℝ} (lt : w < b) (p : 0 < σ) (u : σ ≤ 1) (sw : σ < w)
    {z : ℂ} (hz : |z.im| < w-σ) :
    solve Ω f (z + Ω) - solve Ω f z = f z := by
  have env := h.envelope (p.trans sw) lt
  have inv : Envelope w (A / γ) 6
      (fun k => coefficients f k / divisor Ω k) :=
    quotient_decay_six pg lb ha (fun k => by simpa using env k)
  have sm {y : ℂ} (hy : |y.im| < w-σ) := inv.sum (by positivity) p u hy
  have z' : |(z+(Ω : ℂ)).im| < w-σ := by simpa using hz
  unfold solve sumModes
  rw [← (sm z').1.tsum_sub (sm hz).1,← h.recover ha lt p u sw hz]
  exact tsum_congr fun k => quotient_eq_six pg lb zero k z

end PlasmaLean.Circular.Construction.Flow.RotationSeries
