/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSmoothConstruction
public import Mathlib.Analysis.Complex.Schwarz

/-! # Tangential differentiation for a first order Cauchy problem -/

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

def iterate (A : U → (U →L[ℂ] V) →L[ℂ] V) (f : U → V) : ℕ → U → V
  | 0 => f
  | n+1 => fun x => A x (fderiv ℂ (iterate A f n) x)

def term (A : U → (U →L[ℂ] V) →L[ℂ] V) (f : U → V) (n : ℕ) (p : U × ℂ) :=
  (p.2^n / (n.factorial : ℂ)) • iterate A f n p.1

def solution (A : U → (U →L[ℂ] V) →L[ℂ] V) (f : U → V) (p : U × ℂ) :=
  ∑' n, term A f n p

variable {A : U → (U →L[ℂ] V) →L[ℂ] V} {f : U → V} {x : U}

theorem iterate_analytic (ha : AnalyticAt ℂ A x) (hf : AnalyticAt ℂ f x) (n : ℕ) :
    AnalyticAt ℂ (iterate A f n) x := by
  induction n with
  | zero => exact hf
  | succ n ih => exact ((ha.contDiffAt (n := ⊤)).clm_apply ih.fderiv.contDiffAt).analyticAt

omit [CompleteSpace V] in
theorem ball_derivative {R r M : ℝ} (p : 0 < r)
    (hf : AnalyticOnNhd ℂ f (ball x R)) (bd : ∀ y ∈ ball x R, ‖f y‖ ≤ M)
    {y : U} (hy : y ∈ ball x (R-r)) : ‖fderiv ℂ f y‖ ≤ 2*M/r := by
  have sub : ball y r ⊆ ball x R := by
    intro z hz
    rw [mem_ball] at hy hz ⊢
    linarith [dist_triangle z y x]
  apply Complex.norm_fderiv_le_div_of_mapsTo_ball
    (fun z hz => (hf z (sub hz)).differentiableAt.differentiableWithinAt) _ p
  intro z hz
  rw [mem_closedBall,dist_eq_norm]
  exact (norm_sub_le _ _).trans ((add_le_add (bd z (sub hz)) (bd y (sub (mem_ball_self p)))).trans_eq
    (two_mul M).symm)

end Cauchy

end PlasmaLean.Circular.Construction.Flow
