/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingCorrections

/-! # Derivative bounds with a frequency scale and a reserve of low derivatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace CircleEquation

/-- With reserve l, the first l derivatives cost no powers of d. -/
structure Jet (n l : ℕ) (d A : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ n f
  period : Function.Periodic f (2*π)
  bound : ∀ j : ℕ, j ≤ n → ∀ t, ‖iteratedDeriv j f t‖ ≤ A*d^(j-l)

variable {n l m : ℕ} {d A B : ℝ} {f g : ℝ → ℝ}

theorem Jet.size (a : Jet n l d A f) (t : ℝ) : |f t| ≤ A := by
  simpa using a.bound 0 (Nat.zero_le _) t

theorem Jet.nonneg (a : Jet n l d A f) : 0 ≤ A := (abs_nonneg _).trans (a.size 0)

theorem Jet.weaken (a : Jet n l d A f) (hd : 1 ≤ d) (hm : m ≤ n) (hb : A ≤ B) :
    Jet m l d B f := by
  refine ⟨a.smooth.of_le (by exact_mod_cast hm),a.period,?_⟩
  intro j hj t
  exact (a.bound j (hj.trans hm) t).trans (mul_le_mul_of_nonneg_right hb
    (pow_nonneg (by linarith) _))

end CircleEquation
end PlasmaLean.Circular.Construction.Flow
