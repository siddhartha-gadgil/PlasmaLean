/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularFrameClose

/-! # The strip inverse for an arbitrary angle with first-power divisor bound -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open RotationSeries

namespace NewtonAudit

def Divisors (Ω c : ℝ) : Prop :=
  ∀ k : ℤ, k ≠ 0 → c ≤ |(k:ℝ)| * ‖divisor Ω k‖

variable {Ω c b A d : ℝ} {f : ℂ → ℂ}

theorem Divisors.inverse (a : Divisors Ω c) (pc : 0 < c) (h : Band b A f)
    (ha : 0 ≤ A) (zero : coefficients f 0 = 0) (p : 0 < d) (u : d ≤ 1) (lt : d < b) :
    Band (b-d) (48*(A/c)/d^2) (solve Ω f) ∧
    (RealLine f → RealLine (solve Ω f)) ∧
    ∀ z : ℂ, |z.im| < b-d → solve Ω f (z + Ω) - solve Ω f z = f z := by
  have hp := half_pos p
  have hu : d/2 ≤ 1 := by linarith
  have hw : d/2 < b-d/2 := by linarith
  have small : b-d/2 < b := by linarith
  have env := h.envelope (hp.trans hw) small
  have dv (k : ℤ) (hk : k ≠ 0) : 0 < ‖divisor Ω k‖ :=
    pos_of_mul_pos_right (pc.trans_le (a k hk)) (abs_nonneg _)
  have inv : Envelope (b-d/2) (A/c) 1
      (fun k => coefficients f k / divisor Ω k) := by
    intro k
    by_cases hk : k = 0
    · simp [hk,divisor]
    rw [norm_div,pow_one,div_le_iff₀ (dv k hk)]
    apply (env k).trans
    rw [pow_zero,mul_one]
    convert mul_le_mul_of_nonneg_left (a k hk)
      (show 0 ≤ A/c * Real.exp (-((b-d/2)*|(k:ℝ)|)) by positivity) using 1
    · field_simp
    · ring
  have width : b-d/2-d/2 = b-d := by ring
  refine ⟨?_,fun re x => real_solution re _ x,?_⟩
  · have bd := inv.band (by positivity) hp hu
    rw [width,show 6*2^1*((1:ℕ).factorial:ℝ)*(A/c)/(d/2)^(1+1) = 48*(A/c)/d^2 by
      norm_num; ring] at bd
    exact bd
  intro z hz
  have mem : |z.im| < b-d/2-d/2 := by rwa [width]
  have sm {y : ℂ} (hy : |y.im| < b-d/2-d/2) := inv.sum (by positivity) hp hu hy
  have z' : |(z+(Ω : ℂ)).im| < b-d/2-d/2 := by simpa using mem
  unfold solve sumModes
  rw [← (sm z').1.tsum_sub (sm mem).1,← h.recover ha small hp hu hw mem]
  apply tsum_congr
  intro k
  simp only [term]
  by_cases hk : k = 0
  · simp [hk,zero]
  rw [mul_add,Complex.exp_add,← mul_sub,← mul_sub_one,← divisor,
    mul_left_comm,div_mul_cancel₀ _ (norm_pos_iff.mp (dv k hk)),mul_comm]


end NewtonAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
