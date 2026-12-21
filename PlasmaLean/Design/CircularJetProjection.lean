/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJetReduced

/-! # Passing between low derivatives and frequency-dependent bounds -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace CircleEquation


variable {n l m i : ℕ} {d A B : ℝ} {f : ℝ → ℝ}

theorem Jet.drop (a : Jet n l d A f) (hd : 1 ≤ d) (hm : m ≤ n) (hl : i ≤ l)
    (hb : A ≤ B) : Jet m i d B f := by
  refine ⟨a.smooth.of_le (by exact_mod_cast hm),a.period,?_⟩
  intro j hj t
  apply (a.bound j (hj.trans hm) t).trans
  exact mul_le_mul hb (pow_le_pow_right₀ hd (by omega)) (pow_nonneg (by linarith) _)
    (a.nonneg.trans hb)

theorem Jet.low (a : Jet n l d A f) (hm : m ≤ n) (hl : m ≤ l) :
    Jet m 0 1 A f := by
  refine ⟨a.smooth.of_le (by exact_mod_cast hm),a.period,?_⟩
  intro j hj t
  simpa only [Nat.sub_eq_zero_of_le (hj.trans hl),pow_zero,one_pow] using
    a.bound j (hj.trans hm) t

theorem Jet.div (a : Jet n l d A f) {g : ℝ → ℝ} (b : Jet n l d B (fun x => (g x)⁻¹))
    (hd : 1 ≤ d) : Jet n l d (2^n*A*B) (fun x => f x/g x) := by
  simpa only [div_eq_mul_inv] using a.mul b hd

theorem Jet.line (a : Jet n l d A f) (hd : 1 ≤ d) (c : ℝ) :
    Jet n l d (|c|+A) (fun x => c+f x) :=
  (Jet.const c hd).add a

end CircleEquation
end PlasmaLean.Circular.Construction.Flow
