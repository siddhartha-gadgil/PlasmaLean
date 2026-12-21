/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! # Smooth continuation of a simple root in a Banach parameter -/

public section
namespace PlasmaLean.Circular
open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : ℝ × E → ℝ} {a : ℝ} {z : E}

theorem moving_root (cf : ∀ n : ℕ, ContDiffAt ℝ n f (a,z)) (zero : f (a,z) = 0)
    (simple : fderiv ℝ f (a,z) (1,0) ≠ 0) :
    ∃ l : E → ℝ, l z = a ∧ (∀ n : ℕ, ContDiffAt ℝ n l z) ∧
      ∀ᶠ x in 𝓝 z, f (l x,x) = 0 := by
  let S := ContinuousLinearEquiv.prodComm ℝ E ℝ
  let g := f ∘ S
  have cg (n : ℕ) : ContDiffAt ℝ n g (z,a) :=
    (show ContDiffAt ℝ n f (S (z,a)) from cf n).comp (z,a) S.contDiff.contDiffAt
  let L := fderiv ℝ g (z,a) ∘L ContinuousLinearMap.inr ℝ E ℝ
  have ne : L 1 ≠ 0 := by
    have df := ((cf 1).differentiableAt (by simp)).hasFDerivAt
    have eq : fderiv ℝ g (z,a) = _ := (df.comp (z,a) S.hasFDerivAt).fderiv
    unfold L
    rw [eq]
    exact simple
  have inv : L.IsInvertible := by
    have h (x : ℝ) : L x = x * L 1 := by
      rw [← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]
    apply ContinuousLinearMap.IsInvertible.of_inverse
      (g := (L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    · apply ContinuousLinearMap.ext
      intro x
      change L ((L 1)⁻¹ * x) = x
      rw [h,mul_comm (L 1)⁻¹, mul_assoc,inv_mul_cancel₀ ne,mul_one]
    · apply ContinuousLinearMap.ext
      intro x
      change (L 1)⁻¹ * L x = x
      rw [h x,mul_comm x,← mul_assoc,inv_mul_cancel₀ ne,one_mul]
  refine ⟨(cg 1).implicitFunction (by simp) inv,
    (cg 1).implicitFunction_apply_self (by simp) inv,?_,?_⟩
  · intro n
    have hh := ((cg (n+1)).contDiffAt_implicitFunction (by simp) inv).of_le
      (by exact_mod_cast Nat.le_succ n : (n : WithTop ℕ∞) ≤ ↑(n+1 : ℕ))
    rw [ContDiffAt.implicitFunction_def] at hh ⊢
    exact hh
  · exact ((cg 1).eventually_apply_implicitFunction (by simp) inv).mono fun x hx =>
      hx.trans zero

end PlasmaLean.Circular
