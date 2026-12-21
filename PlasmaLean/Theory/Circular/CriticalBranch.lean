/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # Smooth continuation of a nondegenerate maximum -/

public section
namespace PlasmaLean.Circular
open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem negative_invertible (L : E →L[ℝ] E →L[ℝ] ℝ)
    (neg : ∀ u : E, u ≠ 0 → L u u < 0) : L.IsInvertible := by
  have inj : Function.Injective L.toLinearMap := by
    intro x y h
    by_contra ne
    have e : L (x-y) = 0 := by rw [map_sub,sub_eq_zero]; exact h
    have bad := neg (x-y) (sub_ne_zero.mpr ne)
    rw [e] at bad
    exact (lt_irrefl _ bad)
  have dim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    let e : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
    rw [← e.finrank_eq,Module.finrank_linearMap_self]
  have bij : Function.Bijective L.toLinearMap :=
    ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap bij).toContinuousLinearEquiv,rfl⟩

theorem critical_branch {J : ℝ × E → ℝ} {a : ℝ}
    (cf : ∀ n : ℕ, ContDiffAt ℝ n J (a,0))
    (zero : fderiv ℝ (fun x => J (a,x)) 0 = 0)
    (neg : ∀ u : E, u ≠ 0 → fderiv ℝ (fderiv ℝ (fun x => J (a,x))) 0 u u < 0) :
    ∃ c : ℝ → E, c a = 0 ∧ (∀ n : ℕ, ContDiffAt ℝ n c a) ∧
      ∀ᶠ b in 𝓝 a, fderiv ℝ (fun x => J (b,x)) (c b) = 0 := by
  let g := fun p : ℝ × E => fderiv ℝ (fun x => J (p.1,x)) p.2
  let i := ContinuousLinearMap.inr ℝ ℝ E
  have di (b : ℝ) (x : E) : HasFDerivAt (fun y => (b,y)) i x :=
    (hasFDerivAt_const (𝕜 := ℝ) b x).prodMk (hasFDerivAt_id _)
  have cg (n : ℕ) : ContDiffAt ℝ n g (a,0) := by
    have cd : ContDiffAt ℝ n (fderiv ℝ J) (a,0) :=
      (cf (n+1)).fderiv_right (by simp)
    apply (cd.clm_comp (contDiffAt_const (c := i))).congr_of_eventuallyEq
    filter_upwards [(cf 1).eventually (by simp)] with p hp
    exact ((hp.differentiableAt (by simp)).hasFDerivAt.comp p.2 (di p.1 p.2)).fderiv
  have inv : (fderiv ℝ g (a,0) ∘L i).IsInvertible := by
    have d := ((cg 1).differentiableAt (by simp)).hasFDerivAt
    have eq : fderiv ℝ (fderiv ℝ (fun x => J (a,x))) 0 = fderiv ℝ g (a,0) ∘L i :=
      (d.comp 0 (di a 0)).fderiv
    rw [← eq]
    exact negative_invertible _ neg
  refine ⟨(cg 1).implicitFunction (by simp) inv,
    (cg 1).implicitFunction_apply_self (by simp) inv,?_,?_⟩
  · intro n
    have hh := ((cg (n+1)).contDiffAt_implicitFunction (by simp) inv).of_le
      (by exact_mod_cast Nat.le_succ n : (n : WithTop ℕ∞) ≤ ↑(n+1 : ℕ))
    rw [ContDiffAt.implicitFunction_def] at hh ⊢
    exact hh
  · exact ((cg 1).eventually_apply_implicitFunction (by simp) inv).mono fun _ hx =>
      hx.trans zero

end PlasmaLean.Circular
