/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJetAlgebra
public import PlasmaLean.Design.CircularTameSolver
public import PlasmaLean.Design.CircularBoundedMeans

/-! # A periodic inverse acting on derivative bounds at arbitrary scales -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace CircleEquation


variable {τ s r μ K m d A : ℝ} {f v : ℝ → ℝ} {n l : ℕ}

structure InverseBound (K τ s r μ m : ℝ) (f v : ℝ → ℝ) : Prop where
  data : FourierData τ f m
  centered : Centered s (shift τ s r) μ m f v
  smooth : ∀ n : ℕ, ContDiff ℝ (↑(n+3 : ℕ)) f → ContDiff ℝ n v
  bound : ∀ j : ℕ, ContDiff ℝ (↑(j+3 : ℕ)) f → ∀ M : ℝ,
    (∀ t, ‖iteratedDeriv (j+3) f t‖ ≤ M) → ∀ t, ‖iteratedDeriv j v t‖ ≤ K*M

def Solver (K τ : ℝ) : Prop :=
  ∀ {s r μ : ℝ} {f : ℝ → ℝ}, GoodFrequency τ s r → s ≠ 0 →
    1/4 ≤ μ → ContDiff ℝ 3 f → Function.Periodic f (2*π) →
      ∃ m v, InverseBound K τ s r μ m f v

theorem solver_exists (ht : τ ≠ 0) : ∃ K : ℝ, 1 ≤ K ∧ Solver K τ := by
  obtain ⟨K,hK,solve⟩ := tame_solver ht
  refine ⟨K,hK,?_⟩
  intro s r μ f hf hs hm cf pf
  obtain ⟨m,v,data,hv,b⟩ := solve hf hs hm cf pf
  exact ⟨m,v,data,hv,hv.regular_order hf ht hs hm,b⟩

theorem InverseBound.jet (vsol : InverseBound K τ s r μ m f v)
    (a : Jet (n+3) 0 d A f) :
    Jet n 0 d (K*A*d^3) v := by
  refine ⟨vsol.smooth n a.smooth,vsol.centered.2.1,?_⟩
  intro j hj t
  have h : j+3 ≤ n+3 := by omega
  refine (vsol.bound j (a.smooth.of_le (by exact_mod_cast h)) _ (a.bound _ h) t).trans_eq ?_
  simp only [Nat.sub_zero,pow_add]
  ring

theorem InverseBound.reserve (vsol : InverseBound K τ s r μ m f v)
    (a : Jet (n+3) (l+3) d A f) :
    Jet n l d (K*A) v := by
  refine ⟨vsol.smooth n a.smooth,vsol.centered.2.1,?_⟩
  intro j hj t
  have h : j+3 ≤ n+3 := by omega
  refine (vsol.bound j (a.smooth.of_le (by exact_mod_cast h)) _ (a.bound _ h) t).trans_eq ?_
  rw [show j+3-(l+3) = j-l by omega,mul_assoc]

theorem InverseBound.low (vsol : InverseBound K τ s r μ m f v)
    (a : Jet (n+3) 0 1 A f) :
    Jet n 0 1 (K*A) v := by simpa only [one_pow,mul_one] using vsol.jet a

end CircleEquation
end PlasmaLean.Circular.Construction.Flow
