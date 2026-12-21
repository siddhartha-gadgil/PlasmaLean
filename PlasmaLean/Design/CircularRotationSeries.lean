/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRotationBound

/-! # Holomorphic Fourier series and their first derivatives on narrower strips -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

def sumModes (a : ℤ → ℂ) (z : ℂ) := ∑' k, term a k z

structure Band (b A : ℝ) (f : ℂ → ℂ) : Prop where
  hol : ∀ z : ℂ, |z.im| < b → DifferentiableAt ℂ f z
  bound : ∀ z : ℂ, |z.im| < b → ‖f z‖ ≤ A
  per : ∀ z, f (z+2*π) = f z

variable {b A σ : ℝ} {n : ℕ} {a : ℤ → ℂ}

def Envelope (b A : ℝ) (n : ℕ) (a : ℤ → ℂ) :=
  ∀ k : ℤ, ‖a k‖ ≤ A * |(k:ℝ)|^n * Real.exp (-(b*|(k:ℝ)|))

namespace Envelope
variable (h : Envelope b A n a)
include h

theorem sum (ha : 0 ≤ A) (p : 0 < σ) (u : σ ≤ 1) {z : ℂ} (hz : |z.im| < b-σ) :
    Summable (fun k => term a k z) ∧ ‖sumModes a z‖ ≤ 6*2^n*n.factorial*A/σ^(n+1) := by
  obtain ⟨M,sM,bd,le⟩ := dominated_terms ha h p u
  have sn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => le k z hz) sM
  exact ⟨sn.of_norm,(norm_tsum_le_tsum_norm sn).trans
    ((sn.tsum_le_tsum (fun k => le k z hz) sM).trans bd)⟩

theorem summable (ha : 0 ≤ A) (p : 0 < σ) (u : σ ≤ 1) (lt : σ < b) : Summable a := by
  simpa [term] using (h.sum ha p u (z := 0) (by simpa using sub_pos.mpr lt)).1

theorem derivative : Envelope b A (n+1) (fun j => a j * (Complex.I*j)) := by
  intro k
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_intCast]
  convert mul_le_mul_of_nonneg_right (h k) (abs_nonneg (k:ℝ)) using 1
  ring

theorem diff (ha : 0 ≤ A) (p : 0 < σ) (u : σ ≤ 1) {z : ℂ} (hz : |z.im| < b-σ) :
    HasDerivAt (sumModes a) (sumModes (fun j => a j * (Complex.I*j)) z) z := by
  obtain ⟨M,sM,_,le⟩ := dominated_terms ha h.derivative p u
  have op : IsOpen {w : ℂ | |w.im| < b-σ} := isOpen_lt Complex.continuous_im.abs continuous_const
  obtain ⟨r,pr,inc⟩ := Metric.isOpen_iff.mp op z hz
  have mem := Metric.mem_ball_self (x := z) pr
  exact hasDerivAt_tsum_of_isPreconnected (g := term a)
    (g' := term (fun j => a j * (Complex.I*j))) sM Metric.isOpen_ball
    (convex_ball z r).isPreconnected (fun k y _ => term_deriv a k y)
    (fun k y hy => le k y (inc hy)) mem (h.sum ha p u hz).1 mem

theorem band (ha : 0 ≤ A) (p : 0 < σ) (u : σ ≤ 1) :
    Band (b-σ) (6*2^n*n.factorial*A/σ^(n+1)) (sumModes a) :=
  ⟨fun _ hz => (h.diff ha p u hz).differentiableAt,fun _ hz => (h.sum ha p u hz).2,
    fun z => tsum_congr fun k => term_period a k z⟩

end Envelope

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
