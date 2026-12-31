/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularFrameClose

/-! # The strip inverse for angles with polynomial small divisors -/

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

/-- Cubic small-divisor inequality. The amplitude `c` includes the twist scale. -/
def Cubic (Ω c : ℝ) : Prop :=
  ∀ k : ℤ, k ≠ 0 → c ≤ |(k:ℝ)|^3 * ‖divisor Ω k‖

/-- The Fourier inverse costs `48/r²` times the reciprocal divisor amplitude.
The analytic strip loses `d`, even when the numerical parameter `r` is smaller. -/
def Inversion (Ω c d r : ℝ) : Prop :=
  ∀ ⦃b A : ℝ⦄ ⦃f : ℂ → ℂ⦄, Band b A f → 0 ≤ A → coefficients f 0 = 0 → d < b →
    Band (b-d) (48*(A/c)/r^2) (solve Ω f) ∧
    (RealLine f → RealLine (solve Ω f)) ∧
    ∀ z : ℂ, |z.im| < b-d → solve Ω f (z + Ω) - solve Ω f z = f z

theorem polynomial_inverse {n : ℕ}
    (a : ∀ k : ℤ, k ≠ 0 → c ≤ |(k:ℝ)|^n * ‖divisor Ω k‖) (pc : 0 < c) (h : Band b A f)
    (ha : 0 ≤ A) (zero : coefficients f 0 = 0) (p : 0 < d) (u : d ≤ 1) (lt : d < b) :
    Band (b-d) (6*2^n*(n.factorial:ℝ)*(A/c)/(d/2)^(n+1)) (solve Ω f) ∧
    (RealLine f → RealLine (solve Ω f)) ∧
    ∀ z : ℂ, |z.im| < b-d → solve Ω f (z + Ω) - solve Ω f z = f z := by
  have hp := half_pos p
  have hu : d/2 ≤ 1 := by linarith
  have hw : d/2 < b-d/2 := by linarith
  have small : b-d/2 < b := by linarith
  have env := h.envelope (hp.trans hw) small
  have dv (k : ℤ) (hk : k ≠ 0) : 0 < ‖divisor Ω k‖ :=
    pos_of_mul_pos_right (pc.trans_le (a k hk)) (by positivity)
  have inv : Envelope (b-d/2) (A/c) n
      (fun k => coefficients f k / divisor Ω k) := by
    intro k
    by_cases hk : k = 0
    · simp [hk,divisor]
      positivity
    rw [norm_div,div_le_iff₀ (dv k hk)]
    apply (env k).trans
    rw [pow_zero,mul_one]
    convert mul_le_mul_of_nonneg_left (a k hk)
      (show 0 ≤ A/c * Real.exp (-((b-d/2)*|(k:ℝ)|)) by positivity) using 1
    · field_simp
    · ring
  have width : b-d/2-d/2 = b-d := by ring
  refine ⟨?_,fun re x => real_solution re _ x,?_⟩
  · have bd := inv.band (by positivity) hp hu
    rwa [width] at bd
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


theorem Divisors.inverse (a : Divisors Ω c) (pc : 0 < c) (h : Band b A f)
    (ha : 0 ≤ A) (zero : coefficients f 0 = 0) (p : 0 < d) (u : d ≤ 1) (lt : d < b) :
    Band (b-d) (48*(A/c)/d^2) (solve Ω f) ∧
    (RealLine f → RealLine (solve Ω f)) ∧
    ∀ z : ℂ, |z.im| < b-d → solve Ω f (z + Ω) - solve Ω f z = f z := by
  have h' := polynomial_inverse (n := 1) (Ω := Ω) (c := c)
    (fun k hk => by simpa only [pow_one] using a k hk) pc h ha zero p u lt
  rw [show 6*2^1*((1:ℕ).factorial:ℝ)*(A/c)/(d/2)^(1+1) = 48*(A/c)/d^2 by
    norm_num; ring] at h'
  exact h'

theorem Divisors.inversion (a : Divisors Ω c) (pc : 0 < c) (p : 0 < d) (u : d ≤ 1) :
    Inversion Ω c d d :=
  fun ⦃_ _ _⦄ h ha zero lt => a.inverse pc h ha zero p u lt

/-- A strip loss `d` pays for a fourth power in the cohomological estimate. -/
def cubicRadius (d : ℝ) := d^2 / 10

theorem Cubic.inversion (a : Cubic Ω c) (pc : 0 < c) (p : 0 < d) (u : d ≤ 1) :
    Inversion Ω c d (cubicRadius d) := by
  intro w B g h ha zero lt
  obtain ⟨bd,re,eq⟩ := polynomial_inverse (n := 3) a pc h ha zero p u lt
  refine ⟨bd.enlarge ?_,re,eq⟩
  norm_num [Nat.factorial,cubicRadius]
  field_simp
  nlinarith

end NewtonAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
