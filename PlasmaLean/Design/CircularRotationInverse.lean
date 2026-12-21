/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRotationRecover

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

theorem cohomology {b A σ τ s r : ℝ} {f : ℂ → ℂ}
    (hf : GoodFrequency τ s r) (ht : τ ≠ 0) (hs : s ≠ 0)
    (h : Band b A f) (ha : 0 ≤ A) (zero : coefficients f 0 = 0)
    (p : 0 < σ) (u : σ ≤ 1) (lt : σ < b) :
    let Ω := shift τ s r
    let v := solve Ω f
    let γ := s^2 * (|τ|/(4*π))
    Band (b-σ) (48*(A/γ)/σ^2) v ∧ coefficients v 0 = 0 ∧
      ((∀ x : ℝ, (f x).im = 0) → ∀ x : ℝ, (v x).im = 0) ∧
      ∀ z : ℂ, |z.im| < b-σ → v (z + Ω) - v z = f z ∧
        ‖deriv v z‖ ≤ 384*(A/γ)/σ^3 := by
  let γ := s^2 * (|τ|/(4*π))
  have pos : 0 ≤ A/γ := by unfold γ; positivity
  have hp := half_pos p
  have hu : σ/2 ≤ 1 := by linarith
  have hw : σ/2 < b-σ/2 := by linarith
  have small : b-σ/2 < b := by linarith
  have env := h.envelope (hp.trans hw) small
  have inv : Envelope (b-σ/2) (A/γ) 1
      (fun k => coefficients f k / divisor (shift τ s r) k) :=
    quotient_decay hf ht hs ha (fun k => by simpa using env k)
  have width : b-σ/2-σ/2 = b-σ := by ring
  refine ⟨?_,mean_solution (inv.summable pos hp hu hw),fun re x => real_solution re _ x,?_⟩
  · have bd := inv.band pos hp hu
    rw [width,show 6*2^1*((1:ℕ).factorial:ℝ)*(A/γ)/(σ/2)^(1+1) = 48*(A/γ)/σ^2 by
      norm_num; ring] at bd
    exact bd
  intro z hz
  have mem : |z.im| < b-σ/2-σ/2 := by rwa [width]
  refine ⟨solve_eq hf ht hs h ha zero small hp hu hw mem,?_⟩
  have le := (inv.derivative.sum pos hp hu mem).2
  rw [← (inv.diff pos hp hu mem).deriv] at le
  refine le.trans (le_of_eq ?_)
  change _ = 384*(A/γ)/σ^3
  norm_num [Nat.factorial]
  ring

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
