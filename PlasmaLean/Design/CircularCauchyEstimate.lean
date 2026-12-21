/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCauchyOperator

/-! # Cauchy estimates on a sequence of concentric balls -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Cauchy

open Metric

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
variable {A : U → (U →L[ℂ] V) →L[ℂ] V} {f : U → V} {x : U}
variable {r M : ℝ}

structure Data (A : U → (U →L[ℂ] V) →L[ℂ] V) (f : U → V) (x : U) (r M : ℝ) : Prop where
  rad : 0 < r
  one : 1 ≤ M
  coeff : AnalyticOnNhd ℂ A (ball x (2*r))
  init : AnalyticOnNhd ℂ f (ball x (2*r))
  op : ∀ y ∈ ball x (2*r), ‖A y‖ ≤ M
  size : ∀ y ∈ ball x (2*r), ‖f y‖ ≤ M

theorem Data.iterate_bound (h : Data A f x r M) {s : ℝ} (ps : 0 < s) (n : ℕ)
    {y : U} (hy : y ∈ ball x (2*r-n*s)) :
    ‖iterate A f n y‖ ≤ (2*M/s)^n*M := by
  induction n generalizing y with
  | zero => simpa [iterate] using h.size y (by simpa using hy)
  | succ n ih =>
    have inb (z : U) (hz : z ∈ ball x (2*r-n*s)) : z ∈ ball x (2*r) :=
      ball_subset_ball (sub_le_self _ (by positivity)) hz
    have hy' : y ∈ ball x (2*r-n*s-s) := by
      rw [mem_ball] at hy ⊢
      push_cast at hy
      linarith
    have inner : y ∈ ball x (2*r-n*s) := ball_subset_ball (sub_le_self _ ps.le) hy'
    have b := ball_derivative ps (fun z hz => iterate_analytic (h.coeff _ (inb z hz))
      (h.init _ (inb z hz)) n) (fun _ hz => ih hz) hy'
    rw [iterate]
    refine ((A y).le_opNorm _).trans ((mul_le_mul (h.op _ (inb _ inner)) b
      (norm_nonneg _) (zero_le_one.trans h.one)).trans_eq ?_)
    rw [pow_succ]; ring

theorem Data.inner_bound (h : Data A f x r M) (n : ℕ) {y : U} (hy : y ∈ ball x r) :
    ‖iterate A f n y‖ ≤ (2*M/r)^n * (n:ℝ)^n * M := by
  by_cases hn : n = 0
  · subst n
    simpa [iterate] using h.size y (ball_subset_ball (by linarith [h.rad]) hy)
  have pr := h.rad
  have pn : 0 < (n:ℝ) := by positivity
  have eq : 2*r - n*(r/n) = r := by field_simp; ring
  refine (h.iterate_bound (div_pos pr pn) n (y := y) (by rwa [eq])).trans_eq ?_
  rw [← mul_pow]
  congr 2
  field_simp

end Cauchy

end PlasmaLean.Circular.Construction.Flow
