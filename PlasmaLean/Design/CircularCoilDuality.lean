/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Group.Quotient

/-! # Neumann duality and density of pressure responses -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl

open Set Submodule

variable {T Y : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {P : Set T} {c : T} {Λ : T → T →L[ℝ] ℝ}

/-- The analytic input supplies the boundary identity on annihilators and the
two energy signs. Hahn–Banach on the quotient then gives density modulo constants. -/
theorem dipole_density (pos : ∀ v, 0 ≤ Λ v v)
    (trace : ∀ q : T →L[ℝ] ℝ, q c = 0 → (∀ p ∈ P, q p = 0) →
      ∃ n : T, 0 ≤ q n ∧ (q n = 0 → q = 0) ∧ q + Λ n = 0) :
    closure (Submodule.span ℝ (insert c P) : Set T) = univ := by
  let M := (Submodule.span ℝ (insert c P)).topologicalClosure
  have : IsClosed (M : Set T) := Submodule.isClosed_topologicalClosure _
  apply eq_univ_of_forall
  intro t
  change t ∈ M
  by_contra h
  have nz : M.mkQL t ≠ 0 := fun ht => h ((Submodule.Quotient.mk_eq_zero M).mp ht)
  obtain ⟨l,_,hl⟩ := exists_dual_vector ℝ (M.mkQL t) (norm_ne_zero_iff.mpr nz)
  let q := l.comp M.mkQL
  have ann (x) (hx : x ∈ insert c P) : q x = 0 := by
    have e : M.mkQL x = 0 :=
      (Submodule.Quotient.mk_eq_zero M).mpr (subset_closure (Submodule.subset_span hx))
    exact (congrArg l e).trans (map_zero l)
  obtain ⟨n,hn,strict,eq⟩ := trace q (ann c (mem_insert _ _))
    (fun p hp => ann p (mem_insert_of_mem _ hp))
  have idn : q n + Λ n n = 0 := DFunLike.congr_fun eq n
  have hq := strict (le_antisymm (by linarith [pos n]) hn)
  have z : q t = 0 := DFunLike.congr_fun hq t
  exact (norm_ne_zero_iff.mpr nz) (hl.symm.trans z)

/-- The preimage of the closed span of loop responses is a closed subspace.
Density of the traces makes it the entire space. -/
theorem response_closure {V : Set Y} {R : T →L[ℝ] Y}
    (dense : closure (Submodule.span ℝ (insert c P) : Set T) = univ)
    (rc : R c = 0) (rp : ∀ p ∈ P, R p ∈ closure (Submodule.span ℝ V : Set Y))
    (v : T) : R v ∈ closure (Submodule.span ℝ V : Set Y) := by
  let A := (Submodule.span ℝ V).topologicalClosure
  have inc : Submodule.span ℝ (insert c P) ≤ A.comap R.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro x (rfl | hx)
    · change R x ∈ A
      rw [rc]
      exact A.zero_mem
    exact rp x hx
  have closed : IsClosed (R ⁻¹' (A : Set Y)) :=
    (Submodule.isClosed_topologicalClosure _).preimage R.continuous
  have h := closure_minimal (show (Submodule.span ℝ (insert c P) : Set T) ⊆
    R ⁻¹' (A : Set Y) from fun _ hx => inc hx) closed
  rw [dense] at h
  exact h (mem_univ v)

end PlasmaLean.Circular.CoilControl
