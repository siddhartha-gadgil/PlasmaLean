/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistRecover

/-! # Analytic inverse of the discrete rotation difference at the selected frequencies -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

theorem cohomology_six {b A σ Ω γ : ℝ} {f : ℂ → ℂ}
    (pg : 0 < γ) (lb : ∀ k : ℤ, k ≠ 0 → γ ≤ |(k:ℝ)|^6 * ‖divisor Ω k‖)
    (h : Band b A f) (ha : 0 ≤ A) (zero : coefficients f 0 = 0)
    (p : 0 < σ) (u : σ ≤ 1) (lt : σ < b) :
    let v := solve Ω f
    Band (b-σ) (35389440*(A/γ)/σ^7) v ∧ coefficients v 0 = 0 ∧
      ((∀ x : ℝ, (f x).im = 0) → ∀ x : ℝ, (v x).im = 0) ∧
      ∀ z : ℂ, |z.im| < b-σ → v (z + Ω) - v z = f z ∧
        ‖deriv v z‖ ≤ 990904320*(A/γ)/σ^8 := by
  have pos : 0 ≤ A/γ := by positivity
  have hp := half_pos p
  have hu : σ/2 ≤ 1 := by linarith
  have hw : σ/2 < b-σ/2 := by linarith
  have small : b-σ/2 < b := by linarith
  have env := h.envelope (hp.trans hw) small
  have inv : Envelope (b-σ/2) (A/γ) 6
      (fun k => coefficients f k / divisor Ω k) :=
    quotient_decay_six pg lb ha (fun k => by simpa using env k)
  have width : b-σ/2-σ/2 = b-σ := by ring
  refine ⟨?_,mean_solution (inv.summable pos hp hu hw),fun re x => real_solution re _ x,?_⟩
  · have bd := inv.band pos hp hu
    rw [width,show 6*2^6*((6:ℕ).factorial:ℝ)*(A/γ)/(σ/2)^(6+1) = 35389440*(A/γ)/σ^7 by
      norm_num [Nat.factorial]; ring] at bd
    exact bd
  intro z hz
  have mem : |z.im| < b-σ/2-σ/2 := by rwa [width]
  refine ⟨solve_eq_six pg lb h ha zero small hp hu hw mem,?_⟩
  have le := (inv.derivative.sum pos hp hu mem).2
  rw [← (inv.diff pos hp hu mem).deriv] at le
  refine le.trans (le_of_eq ?_)
  norm_num [Nat.factorial]
  ring

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
