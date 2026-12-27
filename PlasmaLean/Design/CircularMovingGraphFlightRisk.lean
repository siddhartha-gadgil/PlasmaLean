/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphPulseQuadratic

/-! # Exit bounds for finite mixtures of randomly redirected flights -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric



namespace Flights
open scoped RealInnerProductSpace Classical

abbrev Run := Space → Space → ℝ → Space

/-- At each turn choose a fresh axis and toss a fair sign, or mix finitely
many such rules. Later choices can depend on earlier outcomes. A detected
exit counts even if the particle returns before the end of the leg. -/
inductive Risk (X : Run) (U : Set Space) (v h : ℝ) : ℕ → Space → ℝ → Prop
  | done (x : Space) : Risk X U v h 0 x 0
  | turn {n : ℕ} {x u : Space} {p q : ℝ}
      (speed : ‖u‖ = v)
      (left : Risk X U v h n (X x u h) p)
      (right : Risk X U v h n (X x (-u) h) q) :
      Risk X U v h (n+1) x
        (((if ∀ t ∈ Icc 0 h, X x u t ∈ U then p else 1) +
          (if ∀ t ∈ Icc 0 h, X x (-u) t ∈ U then q else 1))/2)
  | mix {n : ℕ} {x : Space} {p q r : ℝ} (weight : r ∈ Icc (0:ℝ) 1)
      (first : Risk X U v h n x p) (second : Risk X U v h n x q) :
      Risk X U v h n x (r*p+(1-r)*q)

variable {X : Run} {U : Set Space} {v h p R D A : ℝ} {n : ℕ} {x z : Space}

theorem Risk.probability (e : Risk X U v h n x p) : p ∈ Icc (0:ℝ) 1 := by
  induction e with
  | done => exact ⟨le_rfl,zero_le_one⟩
  | turn _ _ _ ih jh =>
    obtain ⟨a,b⟩ := ih
    obtain ⟨c,d⟩ := jh
    split_ifs <;> constructor <;> linarith
  | mix w _ _ ih jh =>
    constructor
    · exact add_nonneg (mul_nonneg w.1 ih.1) (mul_nonneg (sub_nonneg.mpr w.2) jh.1)
    · linarith [mul_le_mul_of_nonneg_left ih.2 w.1,
        mul_le_mul_of_nonneg_left jh.2 (sub_nonneg.mpr w.2)]

theorem Risk.exists {u : Space} (hv : ‖u‖ = v) (X : Run) (U : Set Space) (h : ℝ)
    (n : ℕ) (x : Space) : ∃ p, Risk X U v h n x p := by
  induction n generalizing x with
  | zero => exact ⟨_,.done x⟩
  | succ n ih =>
    obtain ⟨_,left⟩ := ih (X x u h)
    obtain ⟨_,right⟩ := ih (X x (-u) h)
    exact ⟨_,.turn hv left right⟩

private theorem second_moment {a b : Space} (hr : ‖x-z‖ ≤ R)
    (ha : ‖a-x‖ ≤ D) (hb : ‖b-x‖ ≤ D) (sum : ‖(a-x)+(b-x)‖ ≤ A) :
    (‖a-z‖^2 + ‖b-z‖^2)/2 ≤ ‖x-z‖^2 + (D^2+R*A) := by
  have e := (real_inner_le_norm (x-z) ((a-x)+(b-x))).trans
    (mul_le_mul hr sum (norm_nonneg _) ((norm_nonneg _).trans hr))
  rw [inner_add_right] at e
  have f := norm_add_sq_real (x-z) (a-x)
  have g := norm_add_sq_real (x-z) (b-x)
  rw [show x-z+(a-x) = a-z by abel] at f
  rw [show x-z+(b-x) = b-z by abel] at g
  linarith [pow_le_pow_left₀ (norm_nonneg _) ha 2,pow_le_pow_left₀ (norm_nonneg _) hb 2]

theorem Risk.bound (e : Risk X U v h n x p) (pr : 0 ≤ R) (pa : 0 ≤ A)
    (step : ∀ y : Space, ‖y-z‖ < R → ∀ u : Space, ‖u‖ = v →
      (∀ t ∈ Icc 0 h, X y u t ∈ U) ∧ ‖X y u h-y‖ ≤ D ∧
        ‖(X y u h-y)+(X y (-u) h-y)‖ ≤ A) :
    R^2*p ≤ ‖x-z‖^2 + n*(D^2+R*A) := by
  induction e with
  | done => simp
  | @turn n y u p q speed left right ih jh =>
    by_cases inside : ‖y-z‖ < R
    · obtain ⟨st,a,c⟩ := step y inside u speed
      obtain ⟨st',b,_⟩ := step y inside (-u) (by rw [norm_neg,speed])
      rw [ite_eq_left st,ite_eq_left st',Nat.cast_succ]
      linarith [second_moment inside.le a b c]
    · have e := (Risk.turn speed left right).probability.2
      exact (mul_le_of_le_one_right (sq_nonneg R) e).trans
        ((pow_le_pow_left₀ pr (le_of_not_gt inside) 2).trans (le_add_of_nonneg_right (by positivity)))
  | mix w _ _ ih jh =>
    linarith [mul_le_mul_of_nonneg_left ih w.1,
      mul_le_mul_of_nonneg_left jh (sub_nonneg.mpr w.2)]

end Flights
end Persist
end PlasmaLean.Circular.Construction.Flow
