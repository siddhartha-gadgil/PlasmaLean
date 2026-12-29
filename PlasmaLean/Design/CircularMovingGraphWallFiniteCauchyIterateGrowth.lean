/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyIterateSteps

/-! # A uniform energy interval for both signs of the time step -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

variable {ι : Type} [Fintype ι] {A : Coeff ι} {E : Profile ι → ℝ} {f : Profile ι}

namespace March

variable {h C : ℝ} {k l : ℤ}

variable {T R : ℝ}

def elapsed (h : ℝ) (k : ℤ) := |(k:ℝ)| * h^2

theorem elapsed_succ (h : ℝ) (n : ℕ) :
    elapsed h ((n:ℤ)+1) = elapsed h n + h^2 := by
  simp only [elapsed,Int.cast_add,Int.cast_one,Int.cast_natCast]
  rw [abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1),
    abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)),add_mul,one_mul]

theorem elapsed_pred (h : ℝ) (n : ℕ) :
    elapsed h (-(n:ℤ)-1) = elapsed h (-(n:ℤ)) + h^2 := by
  rw [show -(n:ℤ)-1 = -((n:ℤ)+1) by omega]
  simp only [elapsed,Int.cast_neg,abs_neg]
  exact elapsed_succ h n

def Pays (A : Coeff ι) (E : Profile ι → ℝ) (h R C : ℝ) :=
  ∀ u, ContDiff ℝ ∞ u → HasCompactSupport u → E u ≤ R →
    ∀ δ : ℝ, |δ| = h^2 → E (update A h δ u) ≤ E u + C*h^2

theorem reserve (p : 0 ≤ C) (budget : E f + C*T ≤ R)
    (window : elapsed h k ≤ T)
    (growth : E (states A f h k) ≤ E f + C*elapsed h k) :
    E (states A f h k) ≤ R :=
  growth.trans ((add_le_add_right (mul_le_mul_of_nonneg_left window p) _).trans budget)

theorem growth (a : Localized A) (c : ContDiff ℝ ∞ f) (b : HasCompactSupport f)
    (pay : Pays A E h R C) (p : 0 ≤ C) (budget : E f + C*T ≤ R)
    (k : ℤ) (window : elapsed h k ≤ T) :
    E (states A f h k) ≤ E f + C*elapsed h k := by
  have step {k l : ℤ} {δ : ℝ}
      (inc : states A f h l = update A h δ (states A f h k))
      (clock : elapsed h l = elapsed h k + h^2) (d : |δ| = h^2)
      (ih : elapsed h k ≤ T → E (states A f h k) ≤ E f + C*elapsed h k)
      (w : elapsed h l ≤ T) : E (states A f h l) ≤ E f + C*elapsed h l := by
    have s : elapsed h k ≤ T := (le_add_of_nonneg_right (sq_nonneg h)).trans (clock ▸ w)
    have z := regular a c b h k
    have e := pay _ z.1 z.2 (reserve p budget s (ih s)) δ d
    rw [inc,clock,mul_add,← add_assoc]
    exact e.trans (add_le_add_left (ih s) _)
  induction k using Int.induction_on with
  | zero => simp [initial,elapsed]
  | succ n ih =>
    exact step (forward (by omega : 0 ≤ (n:ℤ))) (elapsed_succ h n)
      (abs_of_nonneg (sq_nonneg h)) ih window
  | pred n ih =>
    exact step (backward (by omega : -(n:ℤ) ≤ 0)) (elapsed_pred h n)
      ((abs_neg _).trans (abs_of_nonneg (sq_nonneg h))) ih window

end March

end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
