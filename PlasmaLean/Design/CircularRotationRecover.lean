/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRotationSeries
public import PlasmaLean.Design.CircularRotationQuotient
public import PlasmaLean.Design.CircularRotationReal
public import PlasmaLean.Design.CircularModeIdentity

/-! # Recovery of the forcing and inversion of the rotation on a complex strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

variable {b A σ τ s r : ℝ} {f : ℂ → ℂ}

def coefficients (f : ℂ → ℂ) := coeff1 (fun x : ℝ => f x)

theorem Band.envelope (h : Band b A f) {w : ℝ} (pw : 0 < w) (lt : w < b) :
    Envelope w A 0 (coefficients f) := by
  intro k
  simpa only [coefficients,pow_zero,mul_one] using coeff_bound h.hol h.per h.bound pw lt k

theorem Band.recover (h : Band b A f) (ha : 0 ≤ A) {w : ℝ} (lt : w < b)
    (p : 0 < σ) (u : σ ≤ 1) (sw : σ < w) {z : ℂ} (hz : |z.im| < w-σ) :
    sumModes (coefficients f) z = f z := by
  have env := h.envelope (p.trans sw) lt
  apply line_identity (s := w-σ) (env.band ha p u).hol
    (fun y hy => h.hol y (by linarith)) _ hz
  have c : Continuous (fun t : ℝ => f t) := continuous_iff_continuousAt.mpr fun t =>
    (h.hol t (by simpa using (p.trans sw).trans lt)).continuousAt.comp
      Complex.continuous_ofReal.continuousAt
  have per : Function.Periodic (fun t : ℝ => f t) (2*π) := by
    intro t
    simpa using h.per t
  exact fun t => (recover_one c per (env.summable ha p u sw) t).tsum_eq

def solve (Ω : ℝ) (f : ℂ → ℂ) := sumModes (fun k => coefficients f k / divisor Ω k)

theorem solve_eq (hf : GoodFrequency τ s r) (ht : τ ≠ 0) (hs : s ≠ 0)
    (h : Band b A f) (ha : 0 ≤ A) (zero : coefficients f 0 = 0)
    {w : ℝ} (lt : w < b) (p : 0 < σ) (u : σ ≤ 1) (sw : σ < w)
    {z : ℂ} (hz : |z.im| < w-σ) :
    solve (shift τ s r) f (z + shift τ s r) - solve (shift τ s r) f z = f z := by
  have env := h.envelope (p.trans sw) lt
  have inv : Envelope w (A / (s^2 * (|τ|/(4*π)))) 1
      (fun k => coefficients f k / divisor (shift τ s r) k) :=
    quotient_decay hf ht hs ha (fun k => by simpa using env k)
  have sm {y : ℂ} (hy : |y.im| < w-σ) := inv.sum (by positivity) p u hy
  have z' : |(z+(shift τ s r : ℂ)).im| < w-σ := by simpa using hz
  unfold solve sumModes
  rw [← (sm z').1.tsum_sub (sm hz).1,← h.recover ha lt p u sw hz]
  exact tsum_congr fun k => quotient_eq hf ht hs zero k z

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
