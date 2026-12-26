/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.HahnBanach
public import PlasmaLean.Design.CircularMovingTraceEquilibrium

/-! # Fredholm criteria for the pressure derivative between Banach spaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Topology

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem closed_fredholm (L : X →L[ℝ] Y) (cl : IsClosed (L.range : Set Y))
    (fk : FiniteDimensional ℝ L.ker) (fc : FiniteDimensional ℝ (Y ⧸ L.range)) :
    L.IsFredholm := by
  have : CompleteSpace L.range := cl.completeSpace_coe
  refine ⟨?_,cl,fk,fc,Submodule.ClosedComplemented.of_finiteDimensional _⟩
  rw [isStrictMap_iff_isQuotientMap_rangeFactorization]
  exact L.rangeRestrict.isQuotientMap (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩)

/-- A finite algebraic cokernel suffices to prove closed range. Quotienting
by a finite-dimensional complement makes the map surjective, so the open
mapping theorem applies. -/
theorem closed_range_of_finite_coker (L : X →L[ℝ] Y)
    (fc : FiniteDimensional ℝ (Y ⧸ L.range)) : IsClosed (L.range : Set Y) := by
  obtain ⟨A,hA⟩ := Submodule.exists_isCompl L.range
  have : FiniteDimensional ℝ A := Module.Finite.equiv (L.range.quotientEquivOfIsCompl A hA)
  have : IsClosed (A : Set Y) := A.isClosed_of_finiteDimensional
  let T := A.mkQL.comp L
  have onto : Function.Surjective T := by
    intro z
    obtain ⟨y,rfl⟩ := A.mkQ_surjective z
    have hy : y ∈ L.range ⊔ A := by rw [hA.sup_eq_top]; trivial
    obtain ⟨_,⟨x,rfl⟩,a,ha,rfl⟩ := Submodule.mem_sup.mp hy
    refine ⟨x,?_⟩
    change A.mkQ (L x) = A.mkQ (L x + a)
    rw [map_add,show A.mkQ a = 0 from Submodule.Quotient.mk_eq_zero A |>.mpr ha,add_zero]
  have strict := (T.isQuotientMap onto).isStrictMap
  have closed : IsClosed (T.range : Set (Y ⧸ A)) := by
    change IsClosed (Set.range T)
    rw [Set.range_eq_univ.mpr onto]
    exact isClosed_univ
  exact ((L.isStrictMap_isClosed_range_iff_quotient A
    (Submodule.ClosedComplemented.of_finiteDimensional A)).mpr ⟨strict,closed⟩).2

theorem finite_fredholm (L : X →L[ℝ] Y)
    (fk : FiniteDimensional ℝ L.ker) (fc : FiniteDimensional ℝ (Y ⧸ L.range)) :
    L.IsFredholm :=
  closed_fredholm L (closed_range_of_finite_coker L fc) fk fc

end PlasmaLean.Circular.Construction.Flow.Persist
